//! Definitions of a bunch of iterators for `[T]`.

#[macro_use] // import iterator! and forward_iterator!
mod macros;

use safety::requires;

use super::{from_raw_parts, from_raw_parts_mut};
use crate::hint::assert_unchecked;
use crate::iter::{FusedIterator, TrustedLen, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
#[cfg(kani)]
use crate::kani;
use crate::marker::PhantomData;
use crate::mem::{self, SizedTypeProperties};
use crate::num::NonZero;
use crate::ptr::{NonNull, without_provenance, without_provenance_mut};
use crate::ub_checks::Invariant;
use crate::{cmp, fmt};

#[stable(feature = "boxed_slice_into_iter", since = "1.80.0")]
#[cfg(any())] // PREP: orphan rule (core's own impl is used)
impl<T> !Iterator for [T] {}

#[stable(feature = "rust1", since = "1.0.0")]
#[cfg(any())] // PREP: orphan rule (core's own impl is used)
impl<'a, T> IntoIterator for &'a [T] {
    type Item = &'a T;
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[cfg(any())] // PREP: orphan rule (core's own impl is used)
impl<'a, T> IntoIterator for &'a mut [T] {
    type Item = &'a mut T;
    type IntoIter = IterMut<'a, T>;

    fn into_iter(self) -> IterMut<'a, T> {
        self.iter_mut()
    }
}

/// Immutable slice iterator
///
/// This struct is created by the [`iter`] method on [slices].
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// // First, we need a slice to call the `iter` method on:
/// let slice = &[1, 2, 3];
///
/// // Then we call `iter` on the slice to get the `Iter` iterator,
/// // and iterate over it:
/// for element in slice.iter() {
///     println!("{element}");
/// }
///
/// // This for loop actually already works without calling `iter`:
/// for element in slice {
///     println!("{element}");
/// }
/// ```
///
/// [`iter`]: slice::iter
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[doc = "PREP: rustc_diagnostic_item = SliceIter"]
pub struct Iter<'a, T: 'a> {
    /// The pointer to the next element to return, or the past-the-end location
    /// if the iterator is empty.
    ///
    /// This address will be used for all ZST elements, never changed.
    ptr: NonNull<T>,
    /// For non-ZSTs, the non-null pointer to the past-the-end element.
    ///
    /// For ZSTs, this is `ptr::without_provenance_mut(len)`.
    end_or_len: *const T,
    _marker: PhantomData<&'a T>,
}

/*@

// The representation invariant shared by Iter and IterMut: `p` is the `ptr` field, `e` is `end_or_len`, and `n`
// elements remain. If T is zero-sized, `end_or_len` is the length itself; otherwise it points one past the last element.
fix iter_inv<T>(p: *T, e: *T, n: usize) -> bool {
    0 <= n && n <= usize::MAX && slice_ptr_valid::<T>(p, n) && pointer_within_limits(p) && pointer_within_limits(p + n) &&
    if std::mem::size_of::<T>() == 0 { e as usize == n } else { e == p + n }
}
lem iter_inv_facts<T>(p: *T, e: *T, n: usize)
    req iter_inv::<T>(p, e, n) == true;
    ens 0 <= std::mem::size_of::<T>() &*& 0 <= n &*& n <= usize::MAX &*& 0 <= n * std::mem::size_of::<T>() &*& n * std::mem::size_of::<T>() <= isize::MAX &*&
        p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + n) == true &*&
        (std::mem::size_of::<T>() == 0 || e == p + n && e as usize != 0);
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, n, std::mem::size_of::<T>());
}

fix elems_in_limits<T>(p: *T, n: usize) -> bool { pointer_within_limits(p) && pointer_within_limits(p + n) }

// `x * z` is an opaque term for the prover unless x is syntactically a sum; this moves between the two forms.
lem mul_subst(x: i32, y: i32, z: i32)
    req x == y;
    ens x * z == y * z;
{}

lem mul_assoc_len(l: list<bool>, q: i32, a: i32, s: i32)
    req s == q * a;
    ens length(l) * s == (length(l) * q) * a;
{
    match l {
        nil => {
            mul_subst(length(l), 0, s);
            mul_subst(length(l), 0, q);
            mul_subst(length(l) * q, 0, a);
        }
        cons(h, l0) => {
            mul_assoc_len(l0, q, a, s);
            mul_subst(length(l), length(l0) + 1, s);
            mul_subst(length(l), length(l0) + 1, q);
            mul_subst(length(l) * q, length(l0) * q + q, a);
        }
    }
}

lem mul_assoc(m: i32, q: i32, a: i32, s: i32)
    req s == q * a &*& 0 <= m;
    ens m * s == a * (m * q);
{
    let l = repeat(nat_of_int(m), true);
    mul_assoc_len(l, q, a, s);
    mul_subst(length(l), m, s);
    mul_subst(length(l), m, q);
    mul_subst(length(l) * q, m * q, a);
}

lem ptr_add_aligned<T>(p: *T, m: usize)
    req p as usize % std::mem::align_of::<T>() == 0 &*& 0 <= m &*& 0 <= p as usize &*& 0 <= std::mem::size_of::<T>();
    ens (p + m) as usize % std::mem::align_of::<T>() == 0;
{
    let a = std::mem::align_of::<T>();
    let s = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    size_align::<T>();
    div_rem_nonneg(p as usize, a);
    div_rem_nonneg(s, a);
    mul_mono_l(0, m, s);
    mul_assoc(m, s / a, a, s);
    div_rem_nonneg_unique((p as usize) + m * s, a, (p as usize) / a + m * (s / a), 0);
}

// Removing `m` elements at the front: if T is zero-sized the length changes, otherwise the start pointer.
lem iter_inv_advance<T>(p: *T, e: *T, n: usize, m: usize)
    req iter_inv::<T>(p, e, n) == true &*& 0 <= m &*& m <= n;
    ens if std::mem::size_of::<T>() == 0 { iter_inv::<T>(p, (n - m) as *T, n - m) == true &*& p + m == p } else { iter_inv::<T>(p + m, e, n - m) == true } &*&
        pointer_within_limits(p + m) == true &*& 0 <= m * std::mem::size_of::<T>() &*& m * std::mem::size_of::<T>() <= isize::MAX;
{
    iter_inv_facts::<T>(p, e, n);
    mul_mono_l(0, m, std::mem::size_of::<T>());
    mul_mono_l(m, n, std::mem::size_of::<T>());
    size_align::<T>();
    ptr_add_aligned::<T>(p, m);
}

// Removing `m` elements at the back: if T is zero-sized the length changes, otherwise the end pointer.
lem iter_inv_retreat<T>(p: *T, e: *T, n: usize, m: usize)
    req iter_inv::<T>(p, e, n) == true &*& 0 <= m &*& m <= n;
    ens if std::mem::size_of::<T>() == 0 { iter_inv::<T>(p, (n - m) as *T, n - m) == true &*& p + (n - m) == p } else { iter_inv::<T>(p, e - m, n - m) == true &*& e - m == p + (n - m) } &*&
        pointer_within_limits(p + (n - m)) == true &*& (p + (n - m)) as usize != 0 &*& m * std::mem::size_of::<T>() <= isize::MAX;
{
    iter_inv_facts::<T>(p, e, n);
    mul_mono_l(0, m, std::mem::size_of::<T>());
    mul_mono_l(m, n, std::mem::size_of::<T>());
    mul_mono_l(0, n - m, std::mem::size_of::<T>());
}

// What `is_empty!` tests.
lem iter_inv_empty<T>(p: *T, e: *T, n: usize)
    req iter_inv::<T>(p, e, n) == true;
    // The last part is for `==` on NonNull: it may call two pointers with the same address unequal, unless they are the same pointer.
    ens if std::mem::size_of::<T>() == 0 { (n == 0) == (e as usize == 0) } else { (n == 0) == (p as usize == e as usize) && (n != 0 || ref_origin(p) == ref_origin(e)) };
{
    iter_inv_facts::<T>(p, e, n);
    if n == 0 { assert p + 0 == p; }
    if std::mem::size_of::<T>() != 0 && n != 0 { mul_mono_l(1, n, std::mem::size_of::<T>()); }
}

// The empty iterator whose end is its start.
lem iter_inv_end_at_start<T>(p: *T, e: *T, n: usize)
    req iter_inv::<T>(p, e, n) == true;
    ens p + 0 == p &*& (std::mem::size_of::<T>() == 0 || iter_inv::<T>(p, p, 0) == true);
{
    iter_inv_facts::<T>(p, e, n);
}

// The number of remaining elements as a function of the fields, for specs of functions that do not mention it otherwise.
fix iter_len<T>(ptr: std::ptr::NonNull<T>, e: *T) -> usize {
    if std::mem::size_of::<T>() == 0 { e as usize } else { (e as usize - ptr.as_ptr() as usize) / std::mem::size_of::<T>() }
}

lem iter_len_eq<T>(ptr: std::ptr::NonNull<T>, e: *T, n: usize)
    req iter_inv::<T>(ptr.as_ptr(), e, n) == true;
    ens iter_len::<T>(ptr, e) == n;
{
    iter_inv_facts::<T>(ptr.as_ptr(), e, n);
    let s = std::mem::size_of::<T>();
    if s != 0 {
        assert n * s == s * n;
        div_rem_nonneg_unique(n * s, s, n, 0);
    }
}


// The elements of a mutable iterator are the library's slice_elems_fbc (the same text as elems_fbc in ../counted): `n` values at `p`, each owned.

// Ownership of the remaining elements for lifetime 'a. `m` says which iterator it is: mutably borrowed (IterMut, m = true)
// or shared (Iter, m = false). The functions of the `iterator!` macro are verified for both with the same ghost code.
pred iter_elems<'a, T>(m: bool, t: thread_id_t, p: *T, n: usize) =
    if m { full_borrow('a, slice_elems_fbc::<T>(t, p, n)) } else { [_]array_share::<T>('a, t, p, n) };

// Shared elements can be split (and, being shared, also kept whole).
lem array_share_split<T>(l: *T, i: usize)
    req [_]array_share::<T>(?k, ?t, l, ?n) &*& 0 <= i &*& i <= n;
    ens [_]array_share::<T>(k, t, l, i) &*& [_]array_share::<T>(k, t, l + i, n - i);
{
    if i != 0 {
        open array_share::<T>(k, t, l, n);
        array_share_split::<T>(l + 1, i - 1);
    }
    close array_share::<T>(k, t, l, i);
    leak array_share::<T>(k, t, l, i);
}

// A borrow of n elements is a borrow of the first i and a borrow of the others.
lem iter_elems_split<'a, T>(p: *T, i: usize)
    nonghost_callers_only
    req iter_elems::<'a, T>(?m, ?t, p, ?n) &*& 0 <= i &*& i <= n;
    ens iter_elems::<'a, T>(m, t, p, i) &*& iter_elems::<'a, T>(m, t, p + i, n - i);
{
    open iter_elems::<'a, T>(m, t, p, n);
    if m {
        produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, p, n), sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)))() {
            open slice_elems_fbc::<T>(t, p, n)();
            assert array::<T>(p, n, ?vs);
            array_split(p, i);
            foreach_split(vs, own::<T>(t), i);
            close slice_elems_fbc::<T>(t, p, i)();
            close slice_elems_fbc::<T>(t, p + i, n - i)();
            close sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i))();
        } {
            produce_lem_ptr_chunk implies(sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)), slice_elems_fbc::<T>(t, p, n))() {
                open sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i))();
                open slice_elems_fbc::<T>(t, p, i)();
                assert array::<T>(p, i, ?vs1) &*& foreach(vs1, own::<T>(t));
                open slice_elems_fbc::<T>(t, p + i, n - i)();
                assert array::<T>(p + i, n - i, ?vs2) &*& foreach(vs2, own::<T>(t));
                array_join(p);
                foreach_append(vs1, vs2);
                close slice_elems_fbc::<T>(t, p, n)();
            } {
                full_borrow_implies('a, slice_elems_fbc::<T>(t, p, n), sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)));
            }
        }
        full_borrow_split('a, slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i));
    } else {
        array_share_split::<T>(p, i);
    }
    close iter_elems::<'a, T>(m, t, p, i);
    close iter_elems::<'a, T>(m, t, p + i, n - i);
}

// One element of either kind: exactly what `&'a mut T` or `&'a T` owns.
pred iter_elem<'a, T>(m: bool, t: thread_id_t, p: *T) =
    if m { full_borrow('a, <T>.full_borrow_content(t, p)) } else { [_](<T>.share)('a, t, p) };

lem iter_elems_one<'a, T>(p: *T)
    nonghost_callers_only
    req iter_elems::<'a, T>(?m, ?t, p, 1) &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + 1) == true;
    ens iter_elem::<'a, T>(m, t, p);
{
    open iter_elems::<'a, T>(m, t, p, 1);
    if m {
        produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, p, 1), <T>.full_borrow_content(t, p))() {
            open slice_elems_fbc::<T>(t, p, 1)();
            open array::<T>(p, 1, ?vs);
            open array::<T>(p + 1, 0, _);
            open foreach(vs, own::<T>(t));
            open foreach(tail(vs), own::<T>(t));
            open own::<T>(t)(head(vs));
            close_full_borrow_content::<T>(t, p);
        } {
            produce_lem_ptr_chunk implies(<T>.full_borrow_content(t, p), slice_elems_fbc::<T>(t, p, 1))() {
                open_full_borrow_content::<T>(t, p);
                assert *p |-> ?v;
                close own::<T>(t)(v);
                close foreach([], own::<T>(t));
                close foreach([v], own::<T>(t));
                close array::<T>(p + 1, 0, []);
                close array::<T>(p, 1, [v]);
                close slice_elems_fbc::<T>(t, p, 1)();
            } {
                full_borrow_implies('a, slice_elems_fbc::<T>(t, p, 1), <T>.full_borrow_content(t, p));
            }
        }
    } else {
        open array_share::<T>('a, t, p, 1);
    }
    close iter_elem::<'a, T>(m, t, p);
}

lem array_share_sync<T>(t1: thread_id_t, l: *T)
    req [_]array_share::<T>(?k, ?t, l, ?n) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]array_share::<T>(k, t1, l, n);
{
    open array_share::<T>(k, t, l, n);
    if n != 0 {
        Sync::sync::<T>(k, t, t1, l);
        array_share_sync::<T>(t1, l + 1);
    }
    close array_share::<T>(k, t1, l, n);
    leak array_share::<T>(k, t1, l, n);
}

lem array_share_subtype<T0, T1>(k1: lifetime_t, l: *T0)
    req [_]array_share::<T0>(?k, ?t, l, ?n) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& [_]array_share::<T1>(k1, t, l as *T1, n);
{
    open array_share::<T0>(k, t, l, n);
    subtype_layout::<T0, T1>();
    if n != 0 {
        share_subtype::<T0, T1>(k, t, l);
        share_mono::<T1>(k, k1, t, l as *T1);
        array_share_subtype::<T0, T1>(k1, l + 1);
    }
    close array_share::<T1>(k1, t, l as *T1, n);
    leak array_share::<T1>(k1, t, l as *T1, n);
}

// The same two for a whole slice.
lem slice_share_sync<T>(t1: thread_id_t, r: *[T])
    req [_]slice_share::<T>()(?k, ?t, r) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]slice_share::<T>()(k, t1, r);
{
    open slice_share::<T>()(k, t, r);
    array_share_sync::<T>(t1, r as *T);
    assert [?f]array_share::<T>(k, t1, r as *T, r.len());
    close [f]slice_share::<T>()(k, t1, r);
    leak [f]slice_share::<T>()(k, t1, r);
}

lem slice_share_subtype<T0, T1>(k1: lifetime_t, r: *[T0])
    req [_]slice_share::<T0>()(?k, ?t, r) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& [_]slice_share::<T1>()(k1, t, r as *[T1]);
{
    open slice_share::<T0>()(k, t, r);
    subtype_layout::<T0, T1>();
    array_share_subtype::<T0, T1>(k1, r as *T0);
    assert [?f]array_share::<T1>(k1, t, r as *T0 as *T1, r.len());
    close [f]slice_share::<T1>()(k1, t, r as *[T1]);
    leak [f]slice_share::<T1>()(k1, t, r as *[T1]);
}

// What an owned iterator consists of, for both kinds: its fields `ptr` and `e` (end_or_len) describe `n` elements.
pred iter_rep<'a, T>(m: bool, t: thread_id_t, ptr: std::ptr::NonNull<T>, e: *T, n: usize) =
    iter_inv::<T>(ptr.as_ptr(), e, n) == true &*& iter_elems::<'a, T>(m, t, ptr.as_ptr(), n);

// What is known of a shared iterator besides read access to its fields. A shared Iter also gives access to its elements.
// A shared IterMut does not (here): no function verified so far needs it. `a` is the lifetime of the elements.
pred iter_shr<T>(m: bool, a: lifetime_t, t: thread_id_t, ptr: std::ptr::NonNull<T>, e: *T, n: usize) =
    iter_inv::<T>(ptr.as_ptr(), e, n) == true &*& if m { true } else { [_]array_share::<T>(a, t, ptr.as_ptr(), n) };

// Read access to a shared struct without interior mutability.
pred shared_read_token<S>(k: lifetime_t, l: *S, it: S, fq: real, q: real) =
    close_frac_borrow_token(fq, mk_points_to(l, it), q, k);

lem shared_read<S>(l: *S) -> real
    nonghost_callers_only
    req [_]exists::<S>(?it) &*& [_]frac_borrow(?k, mk_points_to::<S>(l, it)) &*& [?q]lifetime_token(k);
    ens [result](*l |-> it) &*& shared_read_token::<S>(k, l, it, result, q);
{
    let fq = open_frac_borrow(k, mk_points_to::<S>(l, it), q);
    open [fq]mk_points_to::<S>(l, it)();
    close shared_read_token::<S>(k, l, it, fq, q);
    return fq;
}

lem shared_unread<S>(l: *S)
    nonghost_callers_only
    req shared_read_token::<S>(?k, l, ?it, ?fq, ?q) &*& [fq](*l |-> it);
    ens [q]lifetime_token(k);
{
    open shared_read_token::<S>(k, l, it, fq, q);
    close [fq]mk_points_to::<S>(l, it)();
    close_frac_borrow(fq, mk_points_to(l, it));
}

// Sending owned elements to another thread, inside a borrow (so without `type_interp` at hand).
lem elems_fbc_send<T>(t0: thread_id_t, t1: thread_id_t, p: *T, n: usize)
    req ghost_rec_perm_top() &*& is_Send(typeid(T)) == true &*& slice_elems_fbc::<T>(t0, p, n)();
    ens ghost_rec_perm_top() &*& slice_elems_fbc::<T>(t1, p, n)();
{
    open slice_elems_fbc::<T>(t0, p, n)();
    ghost_rec_perm_top_weaken(type_depth(typeid(T)));
    {
        lem iter()
            req foreach(?vs, own::<T>(t0)) &*& type_interp::<T>();
            ens foreach(vs, own::<T>(t1)) &*& type_interp::<T>();
        {
            open foreach(vs, own::<T>(t0));
            match vs {
                nil => {}
                cons(v, vs0) => {
                    open own::<T>(t0)(v);
                    Send::send::<T>(t0, t1, v);
                    close own::<T>(t1)(v);
                    iter();
                }
            }
            close foreach(vs, own::<T>(t1));
        }
        assert foreach(?vs, own::<T>(t0));
        {
            pred pre() = foreach(vs, own::<T>(t0));
            pred post() = foreach(vs, own::<T>(t1));
            produce_lem_ptr_chunk with_type_interp_body<T>(pre, post)() {
                open pre();
                iter();
                close post();
            } {
                close pre();
                with_type_interp::<T>();
                open post();
            }
        }
    }
    ghost_rec_perm_top_unweaken();
    close slice_elems_fbc::<T>(t1, p, n)();
}

// Creating the reference to one element, in two steps around the Rust expression that does it. For a shared iterator, the
// shared reference `r` is created in ghost code, and the Rust expression is checked to create that one. VeriFast does not
// track the creation of mutable references yet (`&mut *p` is p), so for a mutable iterator there is nothing to do.
pred elem_deref_token<'a, T>(m: bool, t: thread_id_t, p: *T, r: *T, q: real) =
    if m {
        r == p &*& full_borrow('a, <T>.full_borrow_content(t, p)) &*& [q]lifetime_token('a)
    } else {
        ref_precreated_token(p, r) &*& [_](<T>.share)('a, t, r) &*& [_]frac_borrow('a, ref_initialized_(r)) &*&
        [?fr]ref_initialized(r) &*& close_frac_borrow_token(fr, ref_initialized_(r), q, 'a)
    };

lem elem_deref_start<'a, T>(p: *T) -> *T
    nonghost_callers_only
    req iter_elem::<'a, T>(?m, ?t, p) &*& [?q]lifetime_token('a);
    ens elem_deref_token::<'a, T>(m, t, p, result, q);
{
    open iter_elem::<'a, T>(m, t, p);
    if m {
        close elem_deref_token::<'a, T>(m, t, p, p, q);
        return p;
    } else {
        let r = precreate_ref(p);
        produce_type_interp::<T>();
        init_ref_share::<T>('a, t, r);
        leak type_interp::<T>();
        let fr = open_frac_borrow('a, ref_initialized_(r), q);
        open [fr]ref_initialized_::<T>(r)();
        close elem_deref_token::<'a, T>(m, t, p, r, q);
        return r;
    }
}

// After, for a shared iterator.
lem elem_deref_end_shared<'a, T>(r: *T)
    nonghost_callers_only
    req [?fr]ref_initialized::<T>(r) &*& close_frac_borrow_token(fr, ref_initialized_(r), ?q, 'a);
    ens [q]lifetime_token('a);
{
    close [fr]ref_initialized_::<T>(r)();
    close_frac_borrow(fr, ref_initialized_(r));
}

// ---- Lending one element of a mutable iterator for 'a, with -track_ref_mut (designs/DESIGN_g235_slices_and_lent_2026-12-07.md, step 0). Nothing here is
// trusted. The borrow is open while Rust makes the reference, and is closed again under the new reference's name.

// lend_begin, lend_end and lend_end2 are the library's.
lem elem_lend_begin<'a, T>(p: *T)
    nonghost_callers_only
    req iter_elem::<'a, T>(true, ?t, p) &*& [?q]lifetime_token('a);
    ens close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, p), q) &*& *p |-> ?v &*& <T>.own(t, v);
{
    open iter_elem::<'a, T>(true, t, p);
    lend_begin::<'a, T>(t, p);
}

// One step further: the borrow stays open, but now under the name of p. For a reference that is borrowed again before it is handed out.
lem lend_step<'a, T>(t: thread_id_t, x: *T, p: *T)
    nonghost_callers_only
    req close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), ?q) &*& ref_mut_end_token::<T>(p, x) &*& *p |-> ?v &*& <T>.own(t, v);
    ens close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, p), q) &*& *p |-> ?w &*& <T>.own(t, w);
{
    lend_end::<'a, T>(t, x, p);
    lend_begin::<'a, T>(t, p);
}

// IterMut's next_back_unchecked returns a reference r whose borrow for 'a is still open: rustc borrows r again in the caller, and that asks for `*r`.
// Two steps from x to r, because rustc borrows the reference again on its way out of the function.
lem lend_step2<'a, T>(t: thread_id_t, r: *T)
    nonghost_callers_only
    req ref_mut_end_token::<T>(r, ?y) &*& ref_mut_end_token::<T>(y, ?x) &*& close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), ?q) &*& *r |-> ?v &*& <T>.own(t, v);
    ens close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, r), q) &*& *r |-> ?w &*& <T>.own(t, w);
{
    lend_end2::<'a, T>(t, x, y, r);
    lend_begin::<'a, T>(t, r);
}

// As elem_lend_begin, for an item that `next` returned. Rests on T2, the library's rule open_ref_mut_own.
lem item_lend_begin<'a, T>(t: thread_id_t, x: *T)
    nonghost_callers_only
    req <&'a mut T>.own(t, x as &'a mut T) &*& [?q]lifetime_token('a);
    ens close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), q) &*& *x |-> ?v &*& <T>.own(t, v);
{
    open_ref_mut_own::<'a, T>(t, x as &'a mut T);
    lend_begin::<'a, T>(t, x);
}

// The two ways in which `if_zst!(mut ..)` accesses the field end_or_len: as the length, or as a non-null end pointer.
lem end_or_len_open<T>(f: **T)
    req *f |-> ?e &*& (std::mem::size_of::<T>() == 0 || e as usize != 0);
    ens if std::mem::size_of::<T>() == 0 { *(f as *usize) |-> (e as usize) } else { *(f as *std::ptr::NonNull<T>) |-> ?nn &*& nn.as_ptr() == e };
{
    if std::mem::size_of::<T>() == 0 { std::ptr::ptr_place_to_usize::<T>(f); } else { std::ptr::ptr_place_to_NonNull::<T>(f); }
}


// A returned shared reference can be reborrowed (which rustc does when it is passed on). Not tracked for mutable ones.
pred ref_ready<'a, T>(m: bool, r: *T) = if m { true } else { [_]frac_borrow('a, ref_initialized_(r)) };

// `m` elements of a slice, from index `i`: what `from_raw_parts` and `ptr::add` need. `p` is a real pointer, so it is within limits
// (`produce_limits`), also if the elements take no bytes.
lem subslice_valid<T>(p: *T, n: usize, i: usize, m: usize)
    req slice_ptr_valid::<T>(p, n) == true &*& pointer_within_limits(p) == true &*& 0 <= i &*& 0 <= m &*& i + m <= n;
    ens slice_ptr_valid::<T>(p + i, m) == true &*& pointer_within_limits(p + i) == true &*&
        0 <= i * std::mem::size_of::<T>() &*& i * std::mem::size_of::<T>() <= isize::MAX;
{
    let s = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, i, s);
    mul_mono_l(0, m, s);
    mul_mono_l(i, n, s);
    mul_mono_l(m, n, s);
    mul_mono_l(i + m, n, s);
    ptr_add_aligned::<T>(p, i);
}

// The elements that go with it.
lem subslice_share<T>(p: *T, i: usize, m: usize)
    req [_]array_share::<T>(?k, ?t, p, ?n) &*& 0 <= i &*& 0 <= m &*& i + m <= n;
    ens [_]array_share::<T>(k, t, p + i, m);
{
    array_share_split::<T>(p, i);
    array_share_split::<T>(p + i, m);
}

// A part of a shared slice (for `&v[i..]` and `&v[..n]`).
lem slice_share_part<T>(r: *[T], r1: *[T], i: usize)
    req [_]slice_share::<T>()(?k, ?t, r) &*& pointer_within_limits(r as *T) == true &*&
        r1 as *T == r as *T + i &*& 0 <= i &*& 0 <= r1.len() &*& i + r1.len() <= r.len();
    ens [_]slice_share::<T>()(k, t, r1);
{
    open slice_share::<T>()(k, t, r);
    subslice_valid::<T>(r as *T, r.len(), i, r1.len());
    subslice_share::<T>(r as *T, i, r1.len());
    assert [?f]array_share::<T>(k, t, r as *T + i, r1.len());
    close [f]slice_share::<T>()(k, t, r1);
    leak [f]slice_share::<T>()(k, t, r1);
}

// ---- A new shared slice of elements that are shared for k, for `from_raw_parts`. It needs k's token: k must not have ended, or the memory
// could be gone. The predicates and the first four lemmas are from Challenge 17's proof; the first pair is from VeriFast's slice_ref_creation.rs.

pred slice_ref_initialized_borrow<T>(k: lifetime_t, p: *T, n: i32) =
    if n <= 0 { true } else { [_]frac_borrow(k, ref_initialized_::<T>(p)) &*& slice_ref_initialized_borrow::<T>(k, p + 1, n - 1) };

lem init_slice_ref_share<T>(k: lifetime_t, t: thread_id_t, p: *T)
    nonghost_callers_only
    req slice_ref_init_perm::<T>(p, ?x, ?n) &*& type_interp::<T>() &*& [_]array_share::<T>(k, t, x, n) &*& [?q]lifetime_token(k) &*& 0 <= n;
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, p, n) &*& slice_ref_initialized_borrow::<T>(k, p, n);
{
    open slice_ref_init_perm::<T>(p, x, n);
    open array_share::<T>(k, t, x, n);
    if n > 0 {
        init_ref_share::<T>(k, t, p);
        init_slice_ref_share::<T>(k, t, p + 1);
    }
    close array_share::<T>(k, t, p, n);
    leak array_share::<T>(k, t, p, n);
    close slice_ref_initialized_borrow::<T>(k, p, n);
}

// The new slice's pointer has the same address and limits.
lem slice_ptr_valid_origin<T>(p: *T, x: *T, n: usize)
    req ref_origin(p) == ref_origin(x) &*& slice_ptr_valid::<T>(x, n) == true;
    ens slice_ptr_valid::<T>(p, n) == true;
{
    assert (ref_origin(p) as pointer).address == (p as pointer).address;
    assert (ref_origin(x) as pointer).address == (x as pointer).address;
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    assert pointer_within_limits(ref_origin(p) + n) == pointer_within_limits(p + n);
    assert pointer_within_limits(ref_origin(x) + n) == pointer_within_limits(x + n);
}

// What is left when all n borrows are open and a fraction f of each element's chunk is in use.
pred slice_ref_opened<T>(k: lifetime_t, p: *T, n: i32, f: real, q: real) =
    if n <= 0 { [q]lifetime_token(k) } else {
        close_frac_borrow_token(?f1, ref_initialized_::<T>(p), q/2, k) &*& f < f1 &*& [f1 - f]ref_initialized::<T>(p) &*&
        slice_ref_opened::<T>(k, p + 1, n - 1, ?f2, q/2) &*& f < f2 &*& [f2 - f]slice_ref_initialized::<T>(p + 1, n - 1)
    };

lem open_slice_ref<T>(k: lifetime_t, p: *T, n: i32, q: real) -> real
    nonghost_callers_only
    req slice_ref_initialized_borrow::<T>(k, p, n) &*& [q]lifetime_token(k) &*& 0 < q &*& 0 <= n;
    ens 0 < result &*& [result]slice_ref_initialized::<T>(p, n) &*& slice_ref_opened::<T>(k, p, n, result, q);
{
    open slice_ref_initialized_borrow::<T>(k, p, n);
    if n <= 0 {
        close [1]slice_ref_initialized::<T>(p, n);
        close slice_ref_opened::<T>(k, p, n, 1, q);
        return 1;
    } else {
        let f1 = open_frac_borrow(k, ref_initialized_::<T>(p), q/2);
        open [f1]ref_initialized_::<T>(p)();
        let f2 = open_slice_ref::<T>(k, p + 1, n - 1, q/2);
        let f = if f1 < f2 { f1/2 } else { f2/2 };
        close [f]slice_ref_initialized::<T>(p, n);
        close slice_ref_opened::<T>(k, p, n, f, q);
        return f;
    }
}

lem close_slice_ref<T>(k: lifetime_t, p: *T, n: i32, f: real)
    nonghost_callers_only
    req [f]slice_ref_initialized::<T>(p, n) &*& slice_ref_opened::<T>(k, p, n, f, ?q) &*& 0 <= n;
    ens [q]lifetime_token(k);
{
    open slice_ref_opened::<T>(k, p, n, f, q);
    open [f]slice_ref_initialized::<T>(p, n);
    if n > 0 {
        assert close_frac_borrow_token(?f1, ref_initialized_::<T>(p), q/2, k);
        close [f1]ref_initialized_::<T>(p)();
        close_frac_borrow(f1, ref_initialized_::<T>(p));
        assert slice_ref_opened::<T>(k, p + 1, n - 1, ?f2, q/2);
        close_slice_ref::<T>(k, p + 1, n - 1, f2);
    }
}

// Before `from_raw_parts(x, n)`. The result is the pointer of the slice to be made.
lem new_slice_begin<T>(k: lifetime_t, t: thread_id_t, x: *T, n: usize) -> *T
    nonghost_callers_only
    req type_interp::<T>() &*& [_]array_share::<T>(k, t, x, n) &*& [?q]lifetime_token(k) &*& slice_ptr_valid::<T>(x, n) == true &*& 0 <= n;
    ens type_interp::<T>() &*& slice_ref_precreated_token::<T>(x, n, result) &*& [?f]slice_ref_initialized::<T>(result, n) &*& slice_ref_opened::<T>(k, result, n, f, q) &*&
        [_]array_share::<T>(k, t, result, n) &*& slice_ptr_valid::<T>(result, n) == true &*& ref_origin(result) == ref_origin(x);
{
    let p = precreate_slice_ref::<T>(x, n);
    slice_ptr_valid_origin::<T>(p, x, n);
    init_slice_ref_share::<T>(k, t, p);
    open_slice_ref::<T>(k, p, n, q);
    return p;
}

// After it: the new slice is shared for k.
lem new_slice_end<T>(k: lifetime_t, t: thread_id_t, r: *[T])
    nonghost_callers_only
    req [?f]slice_ref_initialized::<T>(r as *T, r.len()) &*& slice_ref_opened::<T>(k, r as *T, r.len(), f, ?q) &*& [_]array_share::<T>(k, t, r as *T, r.len()) &*&
        slice_ptr_valid::<T>(r as *T, r.len()) == true &*& 0 <= r.len();
    ens [q]lifetime_token(k) &*& [_](<[T]>.share)(k, t, r);
{
    close_slice_ref::<T>(k, r as *T, r.len(), f);
    assert [?g]array_share::<T>(k, t, r as *T, r.len());
    close [g]slice_share::<T>()(k, t, r);
    leak [g]slice_share::<T>()(k, t, r);
}

// The last chunk of n elements, in chunks of s: the remainder, or s if there is none. It is never longer than n.
lem last_chunk_fits(n: usize, s: usize)
    req 0 < n &*& 0 < s;
    ens 0 <= n % s &*& n % s <= n &*& (n % s != 0 || s <= n);
{
    div_rem_nonneg(n, s);
    if n < s {
        div_rem_nonneg_unique(n, s, 0, n);
    }
}

// What an Option of a `&'a [T]` owns.
lem close_slice_option_own<'a, T>(t: thread_id_t, o: std::option::Option<&'a [T]>)
    req match o { Option::None => true, Option::Some(r) => [_](<[T]>.share)('a, t, r) };
    ens <std::option::Option<&'a [T]>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => { close Shared_ref_own::<'a, [T]>()(t, r); }
    }
    close std::option::Option_own::<&'a [T]>(t, o);
}

// The length of the next chunk if `rest` elements remain.
fix chunk_len(rest: usize, size: usize) -> usize { if rest < size { rest } else { size } }

// A returned item can be reborrowed, which rustc does when it is passed on. Not tracked for mutable references.
type_pred_decl <Self>.iter_item_ready : pred(*_);
pred<'a, T> <Iter<'a, T>>.iter_item_ready(r) = [_]frac_borrow('a, ref_initialized_::<T>(r as *T));

// Which of the two iterators a type is.
type_pred_decl <Self>.iter_is_mut : pred(bool);
pred<'a, T> <Iter<'a, T>>.iter_is_mut(m) = m == false;

// An owned iterator with n remaining elements (`.own` hides n).
type_pred_decl <Self>.iter_own_n : pred(thread_id_t, Self, usize);
pred<'a, T> <Iter<'a, T>>.iter_own_n(t, it, n) = iter_rep::<'a, T>(false, t, it.ptr, it.end_or_len, n);

pred<'a, T> <Iter<'a, T>>.own(t, it) = iter_rep::<'a, T>(false, t, it.ptr, it.end_or_len, ?n);

lem Iter_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Iter_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Iter_own::<'a1, T1>(t, Iter::<'a1, T1> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *_ });
{
    open Iter_own::<'a0, T0>(t, v);
    open iter_rep::<'a0, T0>(_, _, _, _, ?n);
    open iter_elems::<'a0, T0>(_, _, _, _);
    subtype_layout::<T0, T1>();
    array_share_subtype::<T0, T1>('a1, v.ptr.as_ptr());
    std::ptr::NonNull_upcast::<T0, T1>(v.ptr);
    let p1 = upcast::<std::ptr::NonNull<T0>, std::ptr::NonNull<T1>>(v.ptr);
    close iter_elems::<'a1, T1>(false, t, p1.as_ptr(), n);
    close iter_rep::<'a1, T1>(false, t, p1, v.end_or_len as *T1, n);
    close Iter_own::<'a1, T1>(t, Iter::<'a1, T1> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *_ });
}

lem Iter_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& Iter_own::<'a, T>(?t0, ?v) &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& Iter_own::<'a, T>(t1, v);
{
    open Iter_own::<'a, T>(t0, v);
    open iter_rep::<'a, T>(_, _, _, _, ?n);
    open iter_elems::<'a, T>(_, _, _, _);
    array_share_sync::<T>(t1, v.ptr.as_ptr());
    close iter_elems::<'a, T>(false, t1, v.ptr.as_ptr(), n);
    close iter_rep::<'a, T>(false, t1, v.ptr, v.end_or_len, n);
    close Iter_own::<'a, T>(t1, v);
}

// Neither iterator has interior mutability, so sharing one is a fractured borrow of its fields.
pred<'a, T> <Iter<'a, T>>.share(k, t, l) =
    [_]exists::<Iter<'a, T>>(?it) &*& [_]frac_borrow(k, mk_points_to(l, it)) &*& [_]iter_shr::<T>(false, 'a, t, it.ptr, it.end_or_len, ?n);

lem Iter_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Iter<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]Iter_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]Iter_share::<'a, T>(k1, t, l);
{
    open Iter_share::<'a, T>(k, t, l);
    assert [_]exists::<Iter<'a, T>>(?it);
    frac_borrow_mono(k, k1, mk_points_to(l, it));
    close Iter_share::<'a, T>(k1, t, l);
    leak Iter_share::<'a, T>(k1, t, l);
}

lem Iter_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *Iter<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Iter_full_borrow_content::<'a, T>(t, l));
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Iter_share::<'a, T>(k, t, l);
{
    open_full_borrow_strong_m_(k, Iter_full_borrow_content::<'a, T>(t, l));
    open Iter_full_borrow_content::<'a, T>(t, l)();
    assert *l |-> ?it;
    open Iter_own::<'a, T>(t, it);
    open iter_rep::<'a, T>(_, _, _, _, ?n);
    open iter_elems::<'a, T>(_, _, _, _);
    close iter_elems::<'a, T>(false, t, it.ptr.as_ptr(), n);
    close iter_shr::<T>(false, 'a, t, it.ptr, it.end_or_len, n);
    leak iter_shr::<T>(false, 'a, t, it.ptr, it.end_or_len, n);
    close mk_points_to::<Iter<'a, T>>(l, it)();
    {
        pred Ctx() = iter_inv::<T>(it.ptr.as_ptr(), it.end_or_len, n) == true &*& iter_elems::<'a, T>(false, t, it.ptr.as_ptr(), n);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, it), Iter_full_borrow_content::<'a, T>(t, l))() {
            open Ctx();
            open mk_points_to::<Iter<'a, T>>(l, it)();
            close iter_rep::<'a, T>(false, t, it.ptr, it.end_or_len, n);
            close Iter_own::<'a, T>(t, it);
            open_points_to(l);
            close Iter_full_borrow_content::<'a, T>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, it));
    close exists::<Iter<'a, T>>(it);
    leak exists::<Iter<'a, T>>(it);
    close Iter_share::<'a, T>(k, t, l);
    leak Iter_share::<'a, T>(k, t, l);
}

lem Iter_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(T)) == true &*& [_]Iter_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]Iter_share::<'a, T>(k, t1, l);
{
    open Iter_share::<'a, T>(k, t0, l);
    assert [_]iter_shr::<T>(false, 'a, t0, ?ptr, ?e, ?n);
    open iter_shr::<T>(false, 'a, t0, ptr, e, n);
    array_share_sync::<T>(t1, ptr.as_ptr());
    close iter_shr::<T>(false, 'a, t1, ptr, e, n);
    leak iter_shr::<T>(false, 'a, t1, ptr, e, n);
    close Iter_share::<'a, T>(k, t1, l);
    leak Iter_share::<'a, T>(k, t1, l);
}

lem init_ref_Iter<'a, T>(p: *Iter<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Iter_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Iter_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Iter_share::<'a, T>(k, t, x);
    assert [_]exists::<Iter<'a, T>>(?it);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, it), q);
    open [?fr]mk_points_to::<Iter<'a, T>>(x, it)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<Iter<'a, T>>(p, it)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> it);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<Iter<'a, T>>(Ctx, fr, mk_points_to(p, it), p, mk_points_to(x, it))() {
            open Ctx();
            open [fr/2]mk_points_to::<Iter<'a, T>>(p, it)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<Iter<'a, T>>(x, it)();
        } {
            close_frac_borrow_for_init_ref_lemma::<Iter<'a, T>>();
        }
    }
    close Iter_share::<'a, T>(k, t, p);
    leak Iter_share::<'a, T>(k, t, p);
}

// `&Iter` is covariant as Iter is (G132).
lem Iter_share_upcast<'a0, 'a1, T0, T1>(k: lifetime_t, t: thread_id_t, l: *Iter<'a0, T0>)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& [_]Iter_share::<'a0, T0>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<Iter<'a0, T0>, Iter<'a1, T1>>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& [_]Iter_share::<'a1, T1>(k, t, l as *Iter<'a1, T1>);
{
    open Iter_share::<'a0, T0>(k, t, l);
    assert [_]exists::<Iter<'a0, T0>>(?v) &*& [_]iter_shr::<T0>(false, 'a0, t, v.ptr, v.end_or_len, ?n);
    let l1 = l as *Iter<'a1, T1>;
    let v1 = upcast::<Iter<'a0, T0>, Iter<'a1, T1>>(v);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<Iter<'a0, T0>>(l, v)();
        points_to_upcast::<Iter<'a0, T0>, Iter<'a1, T1>>(l);
        close [f]mk_points_to::<Iter<'a1, T1>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<Iter<'a1, T1>>(l1, v1)();
            points_to_downcast::<Iter<'a0, T0>, Iter<'a1, T1>>(l, v);
            close [f]mk_points_to::<Iter<'a0, T0>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    Iter_upcast::<'a0, 'a1, T0, T1>(v);
    std::ptr::NonNull_upcast::<T0, T1>(v.ptr);
    open iter_shr::<T0>(false, 'a0, t, v.ptr, v.end_or_len, n);
    subtype_layout::<T0, T1>();
    array_share_subtype::<T0, T1>('a1, v.ptr.as_ptr());
    close iter_shr::<T1>(false, 'a1, t, v1.ptr, v1.end_or_len, n);
    leak iter_shr::<T1>(false, 'a1, t, v1.ptr, v1.end_or_len, n);
    close exists::<Iter<'a1, T1>>(v1);
    leak exists::<Iter<'a1, T1>>(v1);
    close Iter_share::<'a1, T1>(k, t, l1);
    leak Iter_share::<'a1, T1>(k, t, l1);
}

@*/

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug> fmt::Debug for Iter<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Iter").field(&self.as_slice()).finish()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Sync for Iter<'_, T> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Send for Iter<'_, T> {}

impl<'a, T> Iter<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T]) -> Self
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, slice);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Iter<'a, T>>.own(t, result);
    // Nothing here panics: `NonNull::cast` and `without_provenance` cannot (see ../../TRUSTED-BASE.md).
    //@ on_unwind_ens false;
    {
        //@ open [_]slice_share::<T>()('a, t, slice);
        let len = slice.len();
        let ptr: NonNull<T> = NonNull::from_ref(slice).cast();
        // SAFETY: Similar to `IterMut::new`.
        unsafe {
            let end_or_len =
                if T::IS_ZST { without_provenance(len) } else { ptr.as_ptr().add(len) };

            let r = Self { ptr, end_or_len, _marker: PhantomData };
            //@ produce_limits(len);
            //@ close iter_elems::<'a, T>(false, t, ptr.as_ptr(), len);
            //@ close iter_rep::<'a, T>(false, t, ptr, end_or_len, len);
            //@ close Iter_own::<'a, T>(t, r);
            r
        }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter` method on:
    /// let slice = &[1, 2, 3];
    ///
    /// // Then we call `iter` on the slice to get the `Iter` iterator:
    /// let mut iter = slice.iter();
    /// // Here `as_slice` still returns the whole slice, so this prints "[1, 2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // Now, we call the `next` method to remove the first element from the iterator:
    /// iter.next();
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `as_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // The underlying slice has not been modified and still contains three elements,
    /// // so this prints "[1, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use]
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    #[inline]
    pub fn as_slice(&self) -> &'a [T]
    //@ req [_]Iter_share::<'a, T>(?k, ?t, self) &*& [?q]lifetime_token(k) &*& [?qa]lifetime_token('a);
    //@ ens [q]lifetime_token(k) &*& [qa]lifetime_token('a) &*& [_](<[T]>.share)('a, t, result);
    {
        //@ open Iter_share::<'a, T>(k, t, self);
        //@ open iter_shr::<T>(_, _, _, _, _, _);
        //@ let fq = shared_read::<Iter<'a, T>>(self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_readonly(self_ref, 1/2);
        // `&*(self as *const Self)` is what `self` means here; VeriFast checks the creation of the reference if it is written out.
        let r = unsafe { (&*(self as *const Self)).make_slice() };
        //@ end_ref_readonly(self_ref);
        //@ shared_unread::<Iter<'a, T>>(self);
        r
    }
}

iterator! {struct Iter -> *const T, &'a T, const, {/* no mut */}, as_ref, each_ref, {
    fn is_sorted_by<F>(self, mut compare: F) -> bool
    where
        Self: Sized,
        F: FnMut(&Self::Item, &Self::Item) -> bool,
    {
        self.as_slice().is_sorted_by(|a, b| compare(&a, &b))
    }
}}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Iter<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        Iter { ptr: self.ptr, end_or_len: self.end_or_len, _marker: self._marker }
    }
}

#[stable(feature = "slice_iter_as_ref", since = "1.13.0")]
impl<T> AsRef<[T]> for Iter<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

#[unstable(feature = "ub_checks", issue = "none")]
impl<T> Invariant for Iter<'_, T> {
    /// An iterator can be safely used if its pointer can be read for its current length.
    ///
    /// If the type is a ZST or the encoded length is `0`, the only safety requirement is that
    /// its pointer is aligned (since zero-size access is always safe for aligned pointers).
    ///
    /// For other cases, we need to ensure that it is safe to read the memory between
    /// `self.ptr` and `self.end_or_len`.
    fn is_safe(&self) -> bool {
        let ty_size = crate::mem::size_of::<T>();
        // Use `abs_diff` since `end_or_len` may be smaller than `ptr` if `T` is a ZST.
        let distance = self.ptr.addr().get().abs_diff(self.end_or_len.addr());
        if ty_size == 0 || distance == 0 {
            self.ptr.is_aligned()
        } else {
            let slice_ptr: *const [T] =
                crate::ptr::from_raw_parts(self.ptr.as_ptr(), distance / ty_size);
            crate::ub_checks::same_allocation(self.ptr.as_ptr(), self.end_or_len)
                && self.ptr.addr().get() <= self.end_or_len.addr()
                && distance % ty_size == 0
                && crate::ub_checks::can_dereference(slice_ptr)
        }
    }
}

/// Mutable slice iterator.
///
/// This struct is created by the [`iter_mut`] method on [slices].
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// // First, we need a slice to call the `iter_mut` method on:
/// let slice = &mut [1, 2, 3];
///
/// // Then we call `iter_mut` on the slice to get the `IterMut` iterator,
/// // iterate over it and increment each element value:
/// for element in slice.iter_mut() {
///     *element += 1;
/// }
///
/// // We now have "[2, 3, 4]":
/// println!("{slice:?}");
/// ```
///
/// [`iter_mut`]: slice::iter_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct IterMut<'a, T: 'a> {
    /// The pointer to the next element to return, or the past-the-end location
    /// if the iterator is empty.
    ///
    /// This address will be used for all ZST elements, never changed.
    ptr: NonNull<T>,
    /// For non-ZSTs, the non-null pointer to the past-the-end element.
    ///
    /// For ZSTs, this is `ptr::without_provenance_mut(len)`.
    end_or_len: *mut T,
    _marker: PhantomData<&'a mut T>,
}

/*@

pred<'a, T> <IterMut<'a, T>>.iter_item_ready(r) = true;

pred<'a, T> <IterMut<'a, T>>.iter_is_mut(m) = m == true;

// Not used by the proof. next_back_unchecked's postcondition for IterMut has the four parts of this `req` in place of the four parts of this `ens`, which
// it had before (and still has for Iter). So the old postcondition follows from the new one: the new contract is not weaker.
lem open_item_gives_old_post<'a, T>(t: thread_id_t, result: &'a mut T)
    nonghost_callers_only
    req ref_mut_end_token::<T>(result as *T, ?y) &*& ref_mut_end_token::<T>(y, ?x) &*& close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), ?q) &*& *(result as *T) |-> ?v &*& <T>.own(t, v);
    ens [q]lifetime_token('a) &*& <&'a mut T>.own(t, result) &*& <IterMut<'a, T>>.iter_is_mut(?m1) &*& ref_ready::<'a, T>(m1, result as *T);
{
    lend_end2::<'a, T>(t, x, y, result as *T);
    close_ref_mut_own::<'a, T>(t, result);
    close <IterMut<'a, T>>.iter_is_mut(true);
    close ref_ready::<'a, T>(true, result as *T);
}

pred<'a, T> <IterMut<'a, T>>.iter_own_n(t, it, n) = iter_rep::<'a, T>(true, t, it.ptr, it.end_or_len, n);

pred<'a, T> <IterMut<'a, T>>.own(t, it) = iter_rep::<'a, T>(true, t, it.ptr, it.end_or_len, ?n);

// The two pointers of an iterator with n elements left, without the elements.
pred iter_range<T>(ptr: std::ptr::NonNull<T>, e: *T, n: usize) = iter_inv::<T>(ptr.as_ptr(), e, n) == true;

// What `next_back` of IterMut touches: the last element, if there is one. `Zip` calls it when other elements may be lent out (by `__iterator_get_unchecked`),
// so it can't ask for those.
pred iter_last<'a, T>(t: thread_id_t, p: *T, n: usize) = if n == 0 { true } else { iter_elems::<'a, T>(true, t, p + (n - 1), 1) };

// The elements before it. The owner of the whole iterator has both, and owns the iterator again after `next_back`.
pred iter_before_last<'a, T>(t: thread_id_t, p: *T, n: usize) = iter_elems::<'a, T>(true, t, p, n);

lem IterMut_to_last<'a, T>(t: thread_id_t, it: IterMut<'a, T>)
    nonghost_callers_only
    req <IterMut<'a, T>>.own(t, it);
    ens iter_range::<T>(it.ptr, it.end_or_len, ?n) &*& n == iter_len::<T>(it.ptr, it.end_or_len) &*& 0 <= n &*&
        iter_last::<'a, T>(t, it.ptr.as_ptr(), n) &*& iter_before_last::<'a, T>(t, it.ptr.as_ptr(), if n == 0 { 0 } else { n - 1 });
{
    open <IterMut<'a, T>>.own(t, it);
    open iter_rep::<'a, T>(true, t, it.ptr, it.end_or_len, ?n);
    iter_inv_facts::<T>(it.ptr.as_ptr(), it.end_or_len, n);
    iter_len_eq::<T>(it.ptr, it.end_or_len, n);
    if n != 0 { iter_elems_split::<'a, T>(it.ptr.as_ptr(), n - 1); }
    close iter_range::<T>(it.ptr, it.end_or_len, n);
    close iter_last::<'a, T>(t, it.ptr.as_ptr(), n);
    close iter_before_last::<'a, T>(t, it.ptr.as_ptr(), if n == 0 { 0 } else { n - 1 });
}

lem IterMut_from_rest<'a, T>(t: thread_id_t, it: IterMut<'a, T>)
    req iter_range::<T>(it.ptr, it.end_or_len, ?n) &*& iter_before_last::<'a, T>(t, it.ptr.as_ptr(), n);
    ens <IterMut<'a, T>>.own(t, it) &*& n == iter_len::<T>(it.ptr, it.end_or_len);
{
    open iter_range::<T>(it.ptr, it.end_or_len, n);
    open iter_before_last::<'a, T>(t, it.ptr.as_ptr(), n);
    iter_len_eq::<T>(it.ptr, it.end_or_len, n);
    close iter_rep::<'a, T>(true, t, it.ptr, it.end_or_len, n);
    close <IterMut<'a, T>>.own(t, it);
}

lem IterMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& IterMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& IterMut_own::<'a1, T>(t, IterMut::<'a1, T> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *_ });
{
    open IterMut_own::<'a0, T>(t, v);
    open iter_rep::<'a0, T>(_, _, _, _, ?n);
    open iter_elems::<'a0, T>(_, _, _, _);
    full_borrow_mono('a0, 'a1, slice_elems_fbc::<T>(t, v.ptr.as_ptr(), n));
    std::ptr::NonNull_upcast::<T, T>(v.ptr);
    let p1 = upcast::<std::ptr::NonNull<T>, std::ptr::NonNull<T>>(v.ptr);
    close iter_elems::<'a1, T>(true, t, p1.as_ptr(), n);
    close iter_rep::<'a1, T>(true, t, p1, v.end_or_len, n);
    close IterMut_own::<'a1, T>(t, IterMut::<'a1, T> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *_ });
}

lem IterMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& IterMut_own::<'a, T>(?t0, ?v) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& IterMut_own::<'a, T>(t1, v);
{
    open IterMut_own::<'a, T>(t0, v);
    open iter_rep::<'a, T>(_, _, _, _, ?n);
    let p = v.ptr.as_ptr();
    open iter_elems::<'a, T>(_, _, _, _);
    produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t0, p, n), slice_elems_fbc::<T>(t1, p, n))() {
        elems_fbc_send::<T>(t0, t1, p, n);
    } {
        produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t1, p, n), slice_elems_fbc::<T>(t0, p, n))() {
            elems_fbc_send::<T>(t1, t0, p, n);
        } {
            full_borrow_implies('a, slice_elems_fbc::<T>(t0, p, n), slice_elems_fbc::<T>(t1, p, n));
        }
    }
    close iter_elems::<'a, T>(true, t1, p, n);
    close iter_rep::<'a, T>(true, t1, v.ptr, v.end_or_len, n);
    close IterMut_own::<'a, T>(t1, v);
}

// The borrow of a mutable slice is a borrow of its elements.
lem slice_borrow_to_elems<'a, T>(t: thread_id_t, s: *[T])
    nonghost_callers_only
    req full_borrow('a, <[T]>.full_borrow_content(t, s)) &*& [?q]lifetime_token('a);
    ens [q]lifetime_token('a) &*& iter_elems::<'a, T>(true, t, strip_pointer_metadata(s as pointer) as *T, s.len()) &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len()) == true;
{
    let p = strip_pointer_metadata(s as pointer) as *T;
    open_full_borrow(q, 'a, <[T]>.full_borrow_content(t, s));
    open slice_full_borrow_content::<T>(t, s)();
    close slice_full_borrow_content::<T>(t, s)();
    close_full_borrow(<[T]>.full_borrow_content(t, s));
    produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t, s), slice_elems_fbc::<T>(t, p, s.len()))() {
        open slice_full_borrow_content::<T>(t, s)();
        close slice_elems_fbc::<T>(t, p, s.len())();
    } {
        produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, p, s.len()), <[T]>.full_borrow_content(t, s))() {
            open slice_elems_fbc::<T>(t, p, s.len())();
            close slice_full_borrow_content::<T>(t, s)();
        } {
            full_borrow_implies('a, <[T]>.full_borrow_content(t, s), slice_elems_fbc::<T>(t, p, s.len()));
        }
    }
    close iter_elems::<'a, T>(true, t, p, s.len());
}

// And back: a borrow of n elements at p is the borrow of a mutable slice s with that pointer and length.
lem elems_borrow_to_slice<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, s: *[T])
    req full_borrow(k, slice_elems_fbc::<T>(t, p, n)) &*& slice_ptr_valid::<T>(p, n) == true &*& strip_pointer_metadata(s as pointer) as *T == p &*& s.len() == n;
    ens full_borrow(k, <[T]>.full_borrow_content(t, s));
{
    produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t, s), slice_elems_fbc::<T>(t, p, n))() {
        open slice_full_borrow_content::<T>(t, s)();
        close slice_elems_fbc::<T>(t, p, n)();
    } {
        produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, p, n), <[T]>.full_borrow_content(t, s))() {
            open slice_elems_fbc::<T>(t, p, n)();
            close slice_full_borrow_content::<T>(t, s)();
        } {
            full_borrow_implies(k, slice_elems_fbc::<T>(t, p, n), <[T]>.full_borrow_content(t, s));
        }
    }
}

// The last step for a slice s that from_raw_parts_mut made from x (T1): the open borrow of x's elements is closed as the borrow of s.
lem lend_new_slice_end<'a, T>(t: thread_id_t, x: *T, n: usize, s: *[T])
    nonghost_callers_only
    req close_full_borrow_token_strong_('a, slice_elems_fbc::<T>(t, x, n), ?q) &*& slice_mut_ends::<T>(s as *T, x, n) &*& array::<T>(s as *T, n, ?vs) &*& foreach(vs, own::<T>(t)) &*&
        0 <= n &*& s.len() == n &*& slice_ptr_valid::<T>(x, n) == true &*& (s as *T as pointer).address == (x as pointer).address;
    ens full_borrow('a, <[T]>.full_borrow_content(t, s)) &*& [q]lifetime_token('a);
{
    array_inv::<T>();
    assert slice_ptr_valid::<T>(s as *T, n) == true;
    lend_slice_end::<'a, T>(t, x, s as *T, n);
    elems_borrow_to_slice::<T>('a, t, s as *T, n, s);
}

// ---- The mutable chunk iterators. They hold a raw slice (`*mut [T]`), and own the borrow of its elements. The two Exact ones also hold a `&mut [T]`, the remainder.

// The mutable borrow of the n elements at p, with what is needed to make slices of them.
pred mut_part<'a, T>(t: thread_id_t, p: *T, n: usize) =
    pointer_within_limits(p) == true &*& slice_ptr_valid::<T>(p, n) == true &*& 0 <= n &*& iter_elems::<'a, T>(true, t, p, n);

// Split it at index i. The two last facts are what `split_at_mut` and `split_at_mut_unchecked` ask for.
lem mut_part_split<'a, T>(p: *T, i: usize)
    nonghost_callers_only
    req mut_part::<'a, T>(?t, p, ?n) &*& 0 <= i &*& i <= n;
    ens mut_part::<'a, T>(t, p, i) &*& mut_part::<'a, T>(t, p + i, n - i) &*&
        pointer_within_limits(p + i) == true &*& i * std::mem::size_of::<T>() <= isize::MAX;
{
    open mut_part::<'a, T>(t, p, n);
    subslice_valid::<T>(p, n, 0, i);
    subslice_valid::<T>(p, n, i, n - i);
    iter_elems_split::<'a, T>(p, i);
    close mut_part::<'a, T>(t, p, i);
    close mut_part::<'a, T>(t, p + i, n - i);
}

lem mut_part_mono<'a0, 'a1, T>(p: *T)
    req mut_part::<'a0, T>(?t, p, ?n) &*& lifetime_inclusion('a1, 'a0) == true;
    ens mut_part::<'a1, T>(t, p, n);
{
    open mut_part::<'a0, T>(t, p, n);
    open iter_elems::<'a0, T>(true, t, p, n);
    full_borrow_mono('a0, 'a1, slice_elems_fbc::<T>(t, p, n));
    close iter_elems::<'a1, T>(true, t, p, n);
    close mut_part::<'a1, T>(t, p, n);
}

lem mut_part_send<'a, T>(t1: thread_id_t, p: *T)
    req type_interp::<T>() &*& mut_part::<'a, T>(?t0, p, ?n) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& mut_part::<'a, T>(t1, p, n);
{
    open mut_part::<'a, T>(t0, p, n);
    open iter_elems::<'a, T>(true, t0, p, n);
    produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t0, p, n), slice_elems_fbc::<T>(t1, p, n))() {
        elems_fbc_send::<T>(t0, t1, p, n);
    } {
        produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t1, p, n), slice_elems_fbc::<T>(t0, p, n))() {
            elems_fbc_send::<T>(t1, t0, p, n);
        } {
            full_borrow_implies('a, slice_elems_fbc::<T>(t0, p, n), slice_elems_fbc::<T>(t1, p, n));
        }
    }
    close iter_elems::<'a, T>(true, t1, p, n);
    close mut_part::<'a, T>(t1, p, n);
}

// The borrow of a `&'a mut [T]` is such a part.
lem slice_borrow_to_mut_part<'a, T>(t: thread_id_t, s: *[T])
    nonghost_callers_only
    req full_borrow('a, <[T]>.full_borrow_content(t, s)) &*& [?q]lifetime_token('a);
    ens [q]lifetime_token('a) &*& mut_part::<'a, T>(t, s as *T, s.len());
{
    open_full_borrow(q, 'a, <[T]>.full_borrow_content(t, s));
    open slice_full_borrow_content::<T>(t, s)();
    array_inv();
    assert array::<T>(_, _, ?vs);
    length_nonnegative(vs);
    close slice_full_borrow_content::<T>(t, s)();
    close_full_borrow(<[T]>.full_borrow_content(t, s));
    slice_borrow_to_elems::<'a, T>(t, s);
    close mut_part::<'a, T>(t, s as *T, s.len());
}

// What is left of an iterator's elements. If that is nothing, only that the pointer is a valid one for an empty slice (the iterators then set
// it to `&mut []`, which is non-null, aligned and within its limits), so that `&mut *self.v` can be made again.
pred mut_rest<'a, T>(t: thread_id_t, p: *T, n: usize) =
    if n == 0 { pointer_within_limits(p) == true &*& slice_ptr_valid::<T>(p, 0) == true } else { mut_part::<'a, T>(t, p, n) };

lem mut_rest_close<'a, T>(p: *T)
    req mut_part::<'a, T>(?t, p, ?n);
    ens mut_rest::<'a, T>(t, p, n) &*& 0 <= n;
{
    if n == 0 {
        open mut_part::<'a, T>(t, p, n);
        leak iter_elems::<'a, T>(true, t, p, n);
    } else {
        open mut_part::<'a, T>(t, p, n);
        close mut_part::<'a, T>(t, p, n);
    }
    close mut_rest::<'a, T>(t, p, n);
}

// The reverse: what is left is a part, also when it is empty (then the borrow of its no elements is made here).
lem mut_rest_to_part<'a, T>(p: *T)
    nonghost_callers_only
    req mut_rest::<'a, T>(?t, p, ?n);
    ens mut_part::<'a, T>(t, p, n);
{
    open mut_rest::<'a, T>(t, p, n);
    if n == 0 {
        close array::<T>(p, 0, nil);
        close foreach(nil, own::<T>(t));
        close slice_elems_fbc::<T>(t, p, 0)();
        borrow('a, slice_elems_fbc::<T>(t, p, 0));
        leak borrow_end_token('a, slice_elems_fbc::<T>(t, p, 0));
        close iter_elems::<'a, T>(true, t, p, 0);
        close mut_part::<'a, T>(t, p, 0);
    }
}

// Take the first i elements.
lem mut_rest_take<'a, T>(p: *T, i: usize)
    nonghost_callers_only
    req mut_rest::<'a, T>(?t, p, ?n) &*& n != 0 &*& 0 <= i &*& i <= n;
    ens mut_part::<'a, T>(t, p, i) &*& mut_rest::<'a, T>(t, p + i, n - i) &*&
        pointer_within_limits(p + i) == true &*& i * std::mem::size_of::<T>() <= isize::MAX;
{
    open mut_rest::<'a, T>(t, p, n);
    mut_part_split::<'a, T>(p, i);
    mut_rest_close::<'a, T>(p + i);
}

// What `split_at_mut` at index i asks for, with the borrow left whole: if the call panics, the iterator still owns all of it.
lem mut_rest_facts<'a, T>(p: *T, i: usize)
    req mut_rest::<'a, T>(?t, p, ?n) &*& n != 0 &*& 0 <= i &*& i <= n;
    ens mut_rest::<'a, T>(t, p, n) &*& pointer_within_limits(p + i) == true &*& i * std::mem::size_of::<T>() <= isize::MAX;
{
    open mut_rest::<'a, T>(t, p, n);
    open mut_part::<'a, T>(t, p, n);
    subslice_valid::<T>(p, n, i, n - i);
    close mut_part::<'a, T>(t, p, n);
    close mut_rest::<'a, T>(t, p, n);
}

// Take the elements from i on.
lem mut_rest_take_back<'a, T>(p: *T, i: usize)
    nonghost_callers_only
    req mut_rest::<'a, T>(?t, p, ?n) &*& n != 0 &*& 0 <= i &*& i <= n;
    ens mut_rest::<'a, T>(t, p, i) &*& mut_part::<'a, T>(t, p + i, n - i) &*&
        pointer_within_limits(p + i) == true &*& i * std::mem::size_of::<T>() <= isize::MAX;
{
    open mut_rest::<'a, T>(t, p, n);
    mut_part_split::<'a, T>(p, i);
    mut_rest_close::<'a, T>(p);
}

// What a `next_back` touches: one chunk, at the end of the n elements at p (mut_end) or at their beginning (mut_begin, for the two RChunks types). `Zip` calls
// `next_back` when the other chunks may be lent out (by `__iterator_get_unchecked`), so it can't ask for those. Of them it only knows that the n elements are a
// valid slice.
pred mut_end<'a, T>(t: thread_id_t, p: *T, n: usize, m: usize) =
    pointer_within_limits(p) == true &*& slice_ptr_valid::<T>(p, n) == true &*& 0 <= m &*& m <= n &*& mut_part::<'a, T>(t, p + (n - m), m);
pred mut_begin<'a, T>(t: thread_id_t, p: *T, n: usize, m: usize) =
    pointer_within_limits(p) == true &*& slice_ptr_valid::<T>(p, n) == true &*& 0 <= m &*& m <= n &*& mut_part::<'a, T>(t, p, m);

// The owner of all that is left has both, and the rest.
lem mut_rest_to_end<'a, T>(p: *T, m: usize)
    nonghost_callers_only
    req mut_rest::<'a, T>(?t, p, ?n) &*& n != 0 &*& 0 <= m &*& m <= n;
    ens mut_end::<'a, T>(t, p, n, m) &*& mut_rest::<'a, T>(t, p, n - m);
{
    open mut_rest::<'a, T>(t, p, n);
    open mut_part::<'a, T>(t, p, n);
    close mut_part::<'a, T>(t, p, n);
    close mut_rest::<'a, T>(t, p, n);
    mut_rest_take_back::<'a, T>(p, n - m);
    close mut_end::<'a, T>(t, p, n, m);
}

lem mut_rest_to_begin<'a, T>(p: *T, m: usize)
    nonghost_callers_only
    req mut_rest::<'a, T>(?t, p, ?n) &*& n != 0 &*& 0 <= m &*& m <= n;
    ens mut_begin::<'a, T>(t, p, n, m) &*& mut_rest::<'a, T>(t, p + m, n - m);
{
    open mut_rest::<'a, T>(t, p, n);
    open mut_part::<'a, T>(t, p, n);
    close mut_part::<'a, T>(t, p, n);
    close mut_rest::<'a, T>(t, p, n);
    mut_rest_take::<'a, T>(p, m);
    close mut_begin::<'a, T>(t, p, n, m);
}

lem mut_rest_len<'a, T>(p: *T)
    req mut_rest::<'a, T>(?t, p, ?n);
    ens mut_rest::<'a, T>(t, p, n) &*& 0 <= n;
{
    open mut_rest::<'a, T>(t, p, n);
    if n != 0 {
        open mut_part::<'a, T>(t, p, n);
        close mut_part::<'a, T>(t, p, n);
    }
    close mut_rest::<'a, T>(t, p, n);
}

// The length of the last chunk, for 0 < n and 0 < s.
fix last_len(n: usize, s: usize) -> usize { if n % s != 0 { n % s } else { s } }

lem mut_rest_mono<'a0, 'a1, T>(p: *T)
    req mut_rest::<'a0, T>(?t, p, ?n) &*& lifetime_inclusion('a1, 'a0) == true;
    ens mut_rest::<'a1, T>(t, p, n);
{
    open mut_rest::<'a0, T>(t, p, n);
    if n != 0 { mut_part_mono::<'a0, 'a1, T>(p); }
    close mut_rest::<'a1, T>(t, p, n);
}

lem mut_rest_send<'a, T>(t1: thread_id_t, p: *T)
    req type_interp::<T>() &*& mut_rest::<'a, T>(?t0, p, ?n) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& mut_rest::<'a, T>(t1, p, n);
{
    open mut_rest::<'a, T>(t0, p, n);
    if n != 0 { mut_part_send::<'a, T>(t1, p); }
    close mut_rest::<'a, T>(t1, p, n);
}

// The number of chunks of l elements, in chunks of s: rounded up, or only the full ones. This is what `size_hint` computes, and `len` returns. With
// s == 0 those two panic, unless l == 0 (then it is 0).
fix chunks_up(l: usize, s: usize) -> usize { if s == 0 { 0 } else { l / s + (if l % s > 0 { 1 } else { 0 }) } }
fix chunks_down(l: usize, s: usize) -> usize { if s == 0 { 0 } else { l / s } }

// Puts a lifetime's token out of sight during a call (see `nth_back`).
pred token_aside(k: lifetime_t, q: real;) = [q]lifetime_token(k);

// Chunk k starts inside the elements, or a full chunk k fits in them.
lem chunks_up_index(l: usize, s: usize, k: usize)
    req 0 <= l &*& 0 <= s &*& 0 <= k &*& k < chunks_up(l, s);
    ens 0 < s &*& 0 <= k * s &*& k * s < l;
{
    div_rem_nonneg(l, s);
    mul_mono_l(0, k, s);
    if l % s > 0 {
        mul_mono_l(k, l / s, s);
    } else {
        mul_mono_l(k + 1, l / s, s);
    }
}

lem chunks_down_index(l: usize, s: usize, k: usize)
    req 0 <= l &*& 0 <= s &*& 0 <= k &*& k < chunks_down(l, s);
    ens 0 < s &*& 0 <= k * s &*& k * s + s <= l;
{
    div_rem_nonneg(l, s);
    mul_mono_l(0, k, s);
    mul_mono_l(k + 1, l / s, s);
}

// The last k full chunks, at least one.
lem chunks_down_count(l: usize, s: usize, k: usize)
    req 0 <= l &*& 0 <= s &*& 0 < k &*& k <= chunks_down(l, s);
    ens 0 < s &*& s <= k * s &*& k * s <= l;
{
    div_rem_nonneg(l, s);
    mul_mono_l(1, k, s);
    mul_mono_l(k, l / s, s);
}

// Around `&mut *x` for a raw slice x (T3): first the borrow of x's elements is opened.
lem lend_part_begin<'a, T>(t: thread_id_t, p: *T, n: usize)
    nonghost_callers_only
    req mut_part::<'a, T>(t, p, n) &*& [?q]lifetime_token('a);
    ens close_full_borrow_token_strong_('a, slice_elems_fbc::<T>(t, p, n), q) &*& array::<T>(p, n, ?vs) &*& foreach(vs, own::<T>(t)) &*&
        0 <= n &*& slice_ptr_valid::<T>(p, n) == true;
{
    open mut_part::<'a, T>(t, p, n);
    open iter_elems::<'a, T>(true, t, p, n);
    lend_slice_begin::<'a, T>(t, p, n);
}

// Then it is closed as the borrow of the new slice s, which can be returned.
lem lend_part_end<'a, T>(t: thread_id_t, x: *T, n: usize, s: &'a mut [T])
    nonghost_callers_only
    req close_full_borrow_token_strong_('a, slice_elems_fbc::<T>(t, x, n), ?q) &*& slice_mut_ends::<T>(s as *T, x, n) &*& array::<T>(s as *T, n, ?vs) &*& foreach(vs, own::<T>(t)) &*&
        0 <= n &*& s.len() == n &*& slice_ptr_valid::<T>(x, n) == true &*& (s as *T as pointer).address == (x as pointer).address;
    ens <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(s)) &*& [q]lifetime_token('a);
{
    lend_new_slice_end::<'a, T>(t, x, n, s as *[T]);
    close_ref_mut_own::<'a, [T]>(t, s);
    close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::Some(s));
}

// Neither iterator has interior mutability, so sharing one is a fractured borrow of its fields.
pred<'a, T> <IterMut<'a, T>>.share(k, t, l) =
    [_]exists::<IterMut<'a, T>>(?it) &*& [_]frac_borrow(k, mk_points_to(l, it)) &*& [_]iter_shr::<T>(true, 'a, t, it.ptr, it.end_or_len, ?n);

lem IterMut_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *IterMut<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]IterMut_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]IterMut_share::<'a, T>(k1, t, l);
{
    open IterMut_share::<'a, T>(k, t, l);
    assert [_]exists::<IterMut<'a, T>>(?it);
    frac_borrow_mono(k, k1, mk_points_to(l, it));
    close IterMut_share::<'a, T>(k1, t, l);
    leak IterMut_share::<'a, T>(k1, t, l);
}

lem IterMut_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *IterMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, IterMut_full_borrow_content::<'a, T>(t, l));
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]IterMut_share::<'a, T>(k, t, l);
{
    open_full_borrow_strong_m_(k, IterMut_full_borrow_content::<'a, T>(t, l));
    open IterMut_full_borrow_content::<'a, T>(t, l)();
    assert *l |-> ?it;
    open IterMut_own::<'a, T>(t, it);
    open iter_rep::<'a, T>(_, _, _, _, ?n);
    
    close iter_shr::<T>(true, 'a, t, it.ptr, it.end_or_len, n);
    leak iter_shr::<T>(true, 'a, t, it.ptr, it.end_or_len, n);
    close mk_points_to::<IterMut<'a, T>>(l, it)();
    {
        pred Ctx() = iter_inv::<T>(it.ptr.as_ptr(), it.end_or_len, n) == true &*& iter_elems::<'a, T>(true, t, it.ptr.as_ptr(), n);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, it), IterMut_full_borrow_content::<'a, T>(t, l))() {
            open Ctx();
            open mk_points_to::<IterMut<'a, T>>(l, it)();
            close iter_rep::<'a, T>(true, t, it.ptr, it.end_or_len, n);
            close IterMut_own::<'a, T>(t, it);
            open_points_to(l);
            close IterMut_full_borrow_content::<'a, T>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, it));
    close exists::<IterMut<'a, T>>(it);
    leak exists::<IterMut<'a, T>>(it);
    close IterMut_share::<'a, T>(k, t, l);
    leak IterMut_share::<'a, T>(k, t, l);
}

lem IterMut_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(T)) == true &*& [_]IterMut_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]IterMut_share::<'a, T>(k, t1, l);
{
    open IterMut_share::<'a, T>(k, t0, l);
    assert [_]iter_shr::<T>(true, 'a, t0, ?ptr, ?e, ?n);
    open iter_shr::<T>(true, 'a, t0, ptr, e, n);
    
    close iter_shr::<T>(true, 'a, t1, ptr, e, n);
    leak iter_shr::<T>(true, 'a, t1, ptr, e, n);
    close IterMut_share::<'a, T>(k, t1, l);
    leak IterMut_share::<'a, T>(k, t1, l);
}

lem init_ref_IterMut<'a, T>(p: *IterMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]IterMut_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]IterMut_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open IterMut_share::<'a, T>(k, t, x);
    assert [_]exists::<IterMut<'a, T>>(?it);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, it), q);
    open [?fr]mk_points_to::<IterMut<'a, T>>(x, it)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<IterMut<'a, T>>(p, it)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> it);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<IterMut<'a, T>>(Ctx, fr, mk_points_to(p, it), p, mk_points_to(x, it))() {
            open Ctx();
            open [fr/2]mk_points_to::<IterMut<'a, T>>(p, it)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<IterMut<'a, T>>(x, it)();
        } {
            close_frac_borrow_for_init_ref_lemma::<IterMut<'a, T>>();
        }
    }
    close IterMut_share::<'a, T>(k, t, p);
    leak IterMut_share::<'a, T>(k, t, p);
}

// `&IterMut` is covariant as IterMut is (G132).
lem IterMut_share_upcast<'a0, 'a1, T>(k: lifetime_t, t: thread_id_t, l: *IterMut<'a0, T>)
    req type_interp::<T>() &*& [_]IterMut_share::<'a0, T>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*&  is_subtype_of::<IterMut<'a0, T>, IterMut<'a1, T>>() == true;
    ens type_interp::<T>() &*& [_]IterMut_share::<'a1, T>(k, t, l as *IterMut<'a1, T>);
{
    open IterMut_share::<'a0, T>(k, t, l);
    assert [_]exists::<IterMut<'a0, T>>(?v) &*& [_]iter_shr::<T>(true, 'a0, t, v.ptr, v.end_or_len, ?n);
    let l1 = l as *IterMut<'a1, T>;
    let v1 = upcast::<IterMut<'a0, T>, IterMut<'a1, T>>(v);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<IterMut<'a0, T>>(l, v)();
        points_to_upcast::<IterMut<'a0, T>, IterMut<'a1, T>>(l);
        close [f]mk_points_to::<IterMut<'a1, T>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<IterMut<'a1, T>>(l1, v1)();
            points_to_downcast::<IterMut<'a0, T>, IterMut<'a1, T>>(l, v);
            close [f]mk_points_to::<IterMut<'a0, T>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    IterMut_upcast::<'a0, 'a1, T>(v);
    std::ptr::NonNull_upcast::<T, T>(v.ptr);
    open iter_shr::<T>(true, 'a0, t, v.ptr, v.end_or_len, n);
    
    close iter_shr::<T>(true, 'a1, t, v1.ptr, v1.end_or_len, n);
    leak iter_shr::<T>(true, 'a1, t, v1.ptr, v1.end_or_len, n);
    close exists::<IterMut<'a1, T>>(v1);
    leak exists::<IterMut<'a1, T>>(v1);
    close IterMut_share::<'a1, T>(k, t, l1);
    leak IterMut_share::<'a1, T>(k, t, l1);
}

@*/

#[unstable(feature = "ub_checks", issue = "none")]
impl<T> Invariant for IterMut<'_, T> {
    /// This is similar to [Iter] with an extra write requirement.
    ///
    /// It must be safe to write in the memory interval between `self.ptr`
    /// and `self.end_or_len`.
    fn is_safe(&self) -> bool {
        let ty_size = crate::mem::size_of::<T>();
        let distance = self.ptr.addr().get().abs_diff(self.end_or_len.addr());
        if ty_size == 0 || distance == 0 {
            self.ptr.is_aligned()
        } else {
            let slice_ptr: *mut [T] =
                crate::ptr::from_raw_parts_mut(self.ptr.as_ptr(), distance / ty_size);
            crate::ub_checks::same_allocation(self.ptr.as_ptr(), self.end_or_len)
                && self.ptr.addr().get() <= self.end_or_len.addr()
                && distance % ty_size == 0
                && crate::ub_checks::can_dereference(slice_ptr)
                && crate::ub_checks::can_write(slice_ptr)
        }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug> fmt::Debug for IterMut<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IterMut").field(&unsafe { self.make_slice() }).finish()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Sync for IterMut<'_, T> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send> Send for IterMut<'_, T> {}

impl<'a, T> IterMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T]) -> Self
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice));
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <IterMut<'a, T>>.own(t, result);
    //@ on_unwind_ens false;
    {
        // `len` takes a shared slice, and making that needs the elements, so the borrow is open during the call.
        //@ open_full_borrow(q, 'a, <[T]>.full_borrow_content(t, slice));
        //@ open slice_full_borrow_content::<T>(t, slice)();
        let len = slice.len();
        //@ close slice_full_borrow_content::<T>(t, slice)();
        //@ close_full_borrow(<[T]>.full_borrow_content(t, slice));
        //@ slice_borrow_to_elems::<'a, T>(t, slice);
        let ptr: NonNull<T> = NonNull::from_mut(slice).cast();
        // SAFETY: There are several things here:
        //
        // `ptr` has been obtained by `slice.as_ptr()` where `slice` is a valid
        // reference thus it is non-NUL and safe to use and pass to
        // `NonNull::new_unchecked` .
        //
        // Adding `slice.len()` to the starting pointer gives a pointer
        // at the end of `slice`. `end` will never be dereferenced, only checked
        // for direct pointer equality with `ptr` to check if the iterator is
        // done.
        //
        // In the case of a ZST, the end pointer is just the length.  It's never
        // used as a pointer at all, and thus it's fine to have no provenance.
        //
        // See the `next_unchecked!` and `is_empty!` macros as well as the
        // `post_inc_start` method for more information.
        unsafe {
            let end_or_len =
                if T::IS_ZST { without_provenance_mut(len) } else { ptr.as_ptr().add(len) };

            let r = Self { ptr, end_or_len, _marker: PhantomData };
            //@ produce_limits(len);
            //@ close iter_rep::<'a, T>(true, t, ptr, end_or_len, len);
            //@ close IterMut_own::<'a, T>(t, r);
            r
        }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// To avoid creating `&mut` references that alias, this is forced
    /// to consume the iterator.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter_mut` method on:
    /// let mut slice = &mut [1, 2, 3];
    ///
    /// // Then we call `iter_mut` on the slice to get the `IterMut` struct:
    /// let mut iter = slice.iter_mut();
    /// // Now, we call the `next` method to remove the first element of the iterator,
    /// // unwrap and dereference what we get from `next` and increase its value by 1:
    /// *iter.next().unwrap() += 1;
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `into_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.into_slice());
    /// // The underlying slice still contains three elements, but its first element
    /// // was increased by 1, so this prints "[2, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    pub fn into_slice(self) -> &'a mut [T]
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <IterMut<'a, T>>.own(t, self);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, result));
    //@ on_unwind_ens false;
    {
        //@ open IterMut_own::<'a, T>(t, ?self0);
        //@ open iter_rep::<'a, T>(_, t, ?p0, ?e0, ?n);
        //@ let p = p0.as_ptr();
        //@ iter_inv_facts::<T>(p, e0, n);
        //@ open iter_elems::<'a, T>(_, _, _, _);
        //@ lend_slice_begin::<'a, T>(t, p, n);
        //@ close exists::<usize>(n);
        // SAFETY: the iterator was created from a mutable slice with pointer
        // `self.ptr` and length `len!(self)`. This guarantees that all the prerequisites
        // for `from_raw_parts_mut` are fulfilled.
        let r = unsafe { from_raw_parts_mut(self.ptr.as_ptr(), len!(self)) };
        //@ open exists::<usize>(n);
        //@ lend_new_slice_end::<'a, T>(t, p, n, r as *[T]);
        r
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter_mut` method on:
    /// let slice = &mut [1, 2, 3];
    ///
    /// // Then we call `iter_mut` on the slice to get the `IterMut` iterator:
    /// let mut iter = slice.iter_mut();
    /// // Here `as_slice` still returns the whole slice, so this prints "[1, 2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // Now, we call the `next` method to remove the first element from the iterator
    /// // and increment its value:
    /// *iter.next().unwrap() += 1;
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `as_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // The underlying slice still contains three elements, but its first element
    /// // was increased by 1, so this prints "[2, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use]
    #[stable(feature = "slice_iter_mut_as_slice", since = "1.53.0")]
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        unsafe { self.make_slice() }
    }

    /// Views the underlying data as a mutable subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// #![feature(slice_iter_mut_as_mut_slice)]
    ///
    /// let mut slice: &mut [usize] = &mut [1, 2, 3];
    ///
    /// // First, we get the iterator:
    /// let mut iter = slice.iter_mut();
    /// // Then, we get a mutable slice from it:
    /// let mut_slice = iter.as_mut_slice();
    /// // So if we check what the `as_mut_slice` method returned, we have "[1, 2, 3]":
    /// assert_eq!(mut_slice, &mut [1, 2, 3]);
    ///
    /// // We can use it to mutate the slice:
    /// mut_slice[0] = 4;
    /// mut_slice[2] = 5;
    ///
    /// // Next, we can move to the second element of the slice, checking that
    /// // it yields the value we just wrote:
    /// assert_eq!(iter.next(), Some(&mut 4));
    /// // Now `as_mut_slice` returns "[2, 5]":
    /// assert_eq!(iter.as_mut_slice(), &mut [2, 5]);
    /// ```
    #[must_use]
    // FIXME: Uncomment the `AsMut<[T]>` impl when this gets stabilized.
    #[unstable(feature = "slice_iter_mut_as_mut_slice", issue = "93079")]
    pub fn as_mut_slice<'b>(&'b mut self) -> &'b mut [T]
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('b, 'a) == true &*& full_borrow('b, IterMut_full_borrow_content::<'a, T>(t, self));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [q]lifetime_token('b) &*& full_borrow('b, <[T]>.full_borrow_content(t, result));
    //@ on_unwind_ens false;
    {
        //@ open_full_borrow_strong_('b, IterMut_full_borrow_content::<'a, T>(t, self));
        //@ open IterMut_full_borrow_content::<'a, T>(t, self)();
        //@ assert *self |-> ?self0;
        //@ open IterMut_own::<'a, T>(t, self0);
        //@ open iter_rep::<'a, T>(_, t, ?p0, ?e0, ?n);
        //@ let p = p0.as_ptr();
        //@ iter_inv_facts::<T>(p, e0, n);
        //@ open iter_elems::<'a, T>(_, _, _, _);
        // The borrow of the iterator for 'b is split in two: its fields, which stay readable, and its elements, which are lent for 'b.
        //@ close mk_points_to::<IterMut<'a, T>>(self, self0)();
        //@ close full_borrow_('a, slice_elems_fbc::<T>(t, p, n))();
        //@ close sep(mk_points_to::<IterMut<'a, T>>(self, self0), full_borrow_('a, slice_elems_fbc::<T>(t, p, n)))();
        /*@
        {
            pred Ctx() = iter_inv::<T>(p, e0, n) == true;
            close Ctx();
            produce_lem_ptr_chunk restore_full_borrow_(Ctx, sep(mk_points_to::<IterMut<'a, T>>(self, self0), full_borrow_('a, slice_elems_fbc::<T>(t, p, n))), IterMut_full_borrow_content::<'a, T>(t, self))() {
                open Ctx();
                open sep(mk_points_to::<IterMut<'a, T>>(self, self0), full_borrow_('a, slice_elems_fbc::<T>(t, p, n)))();
                open mk_points_to::<IterMut<'a, T>>(self, self0)();
                open full_borrow_('a, slice_elems_fbc::<T>(t, p, n))();
                close iter_elems::<'a, T>(true, t, p, n);
                close iter_rep::<'a, T>(true, t, p0, e0, n);
                close IterMut_own::<'a, T>(t, self0);
                open_points_to(self);
                close IterMut_full_borrow_content::<'a, T>(t, self)();
            } {
                close_full_borrow_strong_();
            }
        }
        @*/
        //@ full_borrow_split('b, mk_points_to::<IterMut<'a, T>>(self, self0), full_borrow_('a, slice_elems_fbc::<T>(t, p, n)));
        //@ full_borrow_unnest('b, 'a, slice_elems_fbc::<T>(t, p, n));
        //@ lifetime_inclusion_glb('b, 'b, 'a);
        //@ full_borrow_mono(lifetime_intersection('b, 'a), 'b, slice_elems_fbc::<T>(t, p, n));
        //@ open_full_borrow(q/2, 'b, mk_points_to::<IterMut<'a, T>>(self, self0));
        //@ open mk_points_to::<IterMut<'a, T>>(self, self0)();
        //@ open_points_to(self);
        //@ lend_slice_begin::<'b, T>(t, p, n);
        //@ close exists::<usize>(n);
        // SAFETY: the iterator was created from a mutable slice with pointer
        // `self.ptr` and length `len!(self)`. This guarantees that all the prerequisites
        // for `from_raw_parts_mut` are fulfilled.
        let r = unsafe { from_raw_parts_mut(self.ptr.as_ptr(), len!(self)) };
        //@ open exists::<usize>(n);
        //@ lend_new_slice_end::<'b, T>(t, p, n, r as *[T]);
        //@ close_points_to(self);
        //@ close mk_points_to::<IterMut<'a, T>>(self, self0)();
        //@ close_full_borrow(mk_points_to::<IterMut<'a, T>>(self, self0));
        //@ leak full_borrow('b, mk_points_to::<IterMut<'a, T>>(self, self0));
        r
    }
}

#[stable(feature = "slice_iter_mut_as_slice", since = "1.53.0")]
impl<T> AsRef<[T]> for IterMut<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

// #[stable(feature = "slice_iter_mut_as_mut_slice", since = "FIXME")]
// impl<T> AsMut<[T]> for IterMut<'_, T> {
//     fn as_mut(&mut self) -> &mut [T] {
//         self.as_mut_slice()
//     }
// }

iterator! {struct IterMut -> *mut T, &'a mut T, mut, {mut}, as_mut, each_mut, {}}

/// An internal abstraction over the splitting iterators, so that
/// splitn, splitn_mut etc can be implemented once.
#[doc(hidden)]
pub(super) trait SplitIter: DoubleEndedIterator {
    /// Marks the underlying iterator as complete, extracting the remaining
    /// portion of the slice.
    fn finish(&mut self) -> Option<Self::Item>;
}

/// An iterator over subslices separated by elements that match a predicate
/// function.
///
/// This struct is created by the [`split`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 33, 20];
/// let mut iter = slice.split(|num| num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40][..]));
/// assert_eq!(iter.next(), Some(&[20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`split`]: slice::split
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Split<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) v: &'a [T],
    pred: P,
    // Used for `SplitAsciiWhitespace` `as_str` method
    pub(crate) finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> Split<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        Self { v: slice, pred, finished: false }
    }
    /// Returns a slice which contains items not yet handled by split.
    /// # Example
    ///
    /// ```
    /// #![feature(split_as_slice)]
    /// let slice = [1,2,3,4,5];
    /// let mut split = slice.split(|v| v % 2 == 0);
    /// assert!(split.next().is_some());
    /// assert_eq!(split.as_slice(), &[3,4,5]);
    /// ```
    #[unstable(feature = "split_as_slice", issue = "96137")]
    pub fn as_slice(&self) -> &'a [T] {
        if self.finished { &[] } else { self.v }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for Split<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Split").field("v", &self.v).field("finished", &self.finished).finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T, P> Clone for Split<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        Split { v: self.v, pred: self.pred.clone(), finished: self.finished }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> Iterator for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        match self.v.iter().position(|x| (self.pred)(x)) {
            None => self.finish(),
            Some(idx) => {
                let (left, right) =
                    // SAFETY: if v.iter().position returns Some(idx), that
                    // idx is definitely a valid index for v
                    unsafe { (self.v.get_unchecked(..idx), self.v.get_unchecked(idx + 1..)) };
                let ret = Some(left);
                self.v = right;
                ret
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len() + 1` empty slices.
            (1, Some(self.v.len() + 1))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> DoubleEndedIterator for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        match self.v.iter().rposition(|x| (self.pred)(x)) {
            None => self.finish(),
            Some(idx) => {
                let (left, right) =
                    // SAFETY: if v.iter().rposition returns Some(idx), then
                    // idx is definitely a valid index for v
                    unsafe { (self.v.get_unchecked(..idx), self.v.get_unchecked(idx + 1..)) };
                let ret = Some(right);
                self.v = left;
                ret
            }
        }
    }
}

impl<'a, T, P> SplitIter for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a [T]> {
        if self.finished {
            None
        } else {
            self.finished = true;
            Some(self.v)
        }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, P> FusedIterator for Split<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over subslices separated by elements that match a predicate
/// function. Unlike `Split`, it contains the matched part as a terminator
/// of the subslice.
///
/// This struct is created by the [`split_inclusive`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 33, 20];
/// let mut iter = slice.split_inclusive(|num| num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40, 33][..]));
/// assert_eq!(iter.next(), Some(&[20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`split_inclusive`]: slice::split_inclusive
/// [slices]: slice
#[stable(feature = "split_inclusive", since = "1.51.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitInclusive<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitInclusive<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        let finished = slice.is_empty();
        Self { v: slice, pred, finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitInclusive<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInclusive")
            .field("v", &self.v)
            .field("finished", &self.finished)
            .finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> Clone for SplitInclusive<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        SplitInclusive { v: self.v, pred: self.pred.clone(), finished: self.finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> Iterator for SplitInclusive<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        let idx =
            self.v.iter().position(|x| (self.pred)(x)).map(|idx| idx + 1).unwrap_or(self.v.len());
        if idx == self.v.len() {
            self.finished = true;
        }
        let ret = Some(&self.v[..idx]);
        self.v = &self.v[idx..];
        ret
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len()` one-element slices,
            // or a single empty slice.
            (1, Some(cmp::max(1, self.v.len())))
        }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> DoubleEndedIterator for SplitInclusive<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        // The last index of self.v is already checked and found to match
        // by the last iteration, so we start searching a new match
        // one index to the left.
        let remainder = if self.v.is_empty() { &[] } else { &self.v[..(self.v.len() - 1)] };
        let idx = remainder.iter().rposition(|x| (self.pred)(x)).map(|idx| idx + 1).unwrap_or(0);
        if idx == 0 {
            self.finished = true;
        }
        let ret = Some(&self.v[idx..]);
        self.v = &self.v[..idx];
        ret
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> FusedIterator for SplitInclusive<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the mutable subslices of the vector which are separated
/// by elements that match `pred`.
///
/// This struct is created by the [`split_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut v = [10, 40, 30, 20, 60, 50];
/// let iter = v.split_mut(|num| *num % 3 == 0);
/// ```
///
/// [`split_mut`]: slice::split_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a mut [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        Self { v: slice, pred, finished: false }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitMut").field("v", &self.v).field("finished", &self.finished).finish()
    }
}

impl<'a, T, P> SplitIter for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            None
        } else {
            self.finished = true;
            Some(mem::take(&mut self.v))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> Iterator for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        match self.v.iter().position(|x| (self.pred)(x)) {
            None => self.finish(),
            Some(idx) => {
                let tmp = mem::take(&mut self.v);
                // idx is the index of the element we are splitting on. We want to set self to the
                // region after idx, and return the subslice before and not including idx.
                // So first we split after idx
                let (head, tail) = tmp.split_at_mut(idx + 1);
                self.v = tail;
                // Then return the subslice up to but not including the found element
                Some(&mut head[..idx])
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len() + 1` empty slices.
            (1, Some(self.v.len() + 1))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> DoubleEndedIterator for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = {
            // work around borrowck limitations
            let pred = &mut self.pred;
            self.v.iter().rposition(|x| (*pred)(x))
        };
        match idx_opt {
            None => self.finish(),
            Some(idx) => {
                let tmp = mem::take(&mut self.v);
                let (head, tail) = tmp.split_at_mut(idx);
                self.v = head;
                Some(&mut tail[1..])
            }
        }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, P> FusedIterator for SplitMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the mutable subslices of the vector which are separated
/// by elements that match `pred`. Unlike `SplitMut`, it contains the matched
/// parts in the ends of the subslices.
///
/// This struct is created by the [`split_inclusive_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut v = [10, 40, 30, 20, 60, 50];
/// let iter = v.split_inclusive_mut(|num| *num % 3 == 0);
/// ```
///
/// [`split_inclusive_mut`]: slice::split_inclusive_mut
/// [slices]: slice
#[stable(feature = "split_inclusive", since = "1.51.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitInclusiveMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a mut [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitInclusiveMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        let finished = slice.is_empty();
        Self { v: slice, pred, finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitInclusiveMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInclusiveMut")
            .field("v", &self.v)
            .field("finished", &self.finished)
            .finish()
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> Iterator for SplitInclusiveMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = {
            // work around borrowck limitations
            let pred = &mut self.pred;
            self.v.iter().position(|x| (*pred)(x))
        };
        let idx = idx_opt.map(|idx| idx + 1).unwrap_or(self.v.len());
        if idx == self.v.len() {
            self.finished = true;
        }
        let tmp = mem::take(&mut self.v);
        let (head, tail) = tmp.split_at_mut(idx);
        self.v = tail;
        Some(head)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len()` one-element slices,
            // or a single empty slice.
            (1, Some(cmp::max(1, self.v.len())))
        }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> DoubleEndedIterator for SplitInclusiveMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = if self.v.is_empty() {
            None
        } else {
            // work around borrowck limitations
            let pred = &mut self.pred;

            // The last index of self.v is already checked and found to match
            // by the last iteration, so we start searching a new match
            // one index to the left.
            let remainder = &self.v[..(self.v.len() - 1)];
            remainder.iter().rposition(|x| (*pred)(x))
        };
        let idx = idx_opt.map(|idx| idx + 1).unwrap_or(0);
        if idx == 0 {
            self.finished = true;
        }
        let tmp = mem::take(&mut self.v);
        let (head, tail) = tmp.split_at_mut(idx);
        self.v = head;
        Some(tail)
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> FusedIterator for SplitInclusiveMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over subslices separated by elements that match a predicate
/// function, starting from the end of the slice.
///
/// This struct is created by the [`rsplit`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [11, 22, 33, 0, 44, 55];
/// let mut iter = slice.rsplit(|num| *num == 0);
/// assert_eq!(iter.next(), Some(&[44, 55][..]));
/// assert_eq!(iter.next(), Some(&[11, 22, 33][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rsplit`]: slice::rsplit
/// [slices]: slice
#[stable(feature = "slice_rsplit", since = "1.27.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplit<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: Split<'a, T, P>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplit<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        Self { inner: Split::new(slice, pred) }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplit<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplit")
            .field("v", &self.inner.v)
            .field("finished", &self.inner.finished)
            .finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> Clone for RSplit<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        RSplit { inner: self.inner.clone() }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> Iterator for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        self.inner.next_back()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> DoubleEndedIterator for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        self.inner.next()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> SplitIter for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a [T]> {
        self.inner.finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> FusedIterator for RSplit<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the subslices of the vector which are separated
/// by elements that match `pred`, starting from the end of the slice.
///
/// This struct is created by the [`rsplit_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [11, 22, 33, 0, 44, 55];
/// let iter = slice.rsplit_mut(|num| *num == 0);
/// ```
///
/// [`rsplit_mut`]: slice::rsplit_mut
/// [slices]: slice
#[stable(feature = "slice_rsplit", since = "1.27.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: SplitMut<'a, T, P>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        Self { inner: SplitMut::new(slice, pred) }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitMut")
            .field("v", &self.inner.v)
            .field("finished", &self.inner.finished)
            .finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> SplitIter for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a mut [T]> {
        self.inner.finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> Iterator for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        self.inner.next_back()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> DoubleEndedIterator for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        self.inner.next()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> FusedIterator for RSplitMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An private iterator over subslices separated by elements that
/// match a predicate function, splitting at most a fixed number of
/// times.
#[derive(Debug)]
struct GenericSplitN<I> {
    iter: I,
    count: usize,
}

impl<T, I: SplitIter<Item = T>> Iterator for GenericSplitN<I> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        match self.count {
            0 => None,
            1 => {
                self.count -= 1;
                self.iter.finish()
            }
            _ => {
                self.count -= 1;
                self.iter.next()
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lower, upper_opt) = self.iter.size_hint();
        (
            cmp::min(self.count, lower),
            Some(upper_opt.map_or(self.count, |upper| cmp::min(self.count, upper))),
        )
    }
}

/// An iterator over subslices separated by elements that match a predicate
/// function, limited to a given number of splits.
///
/// This struct is created by the [`splitn`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 30, 20, 60, 50];
/// let mut iter = slice.splitn(2, |num| *num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40][..]));
/// assert_eq!(iter.next(), Some(&[20, 60, 50][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`splitn`]: slice::splitn
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitN<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<Split<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitN<'a, T, P> {
    #[inline]
    pub(super) fn new(s: Split<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitN<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitN").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a
/// predicate function, limited to a given number of splits, starting
/// from the end of the slice.
///
/// This struct is created by the [`rsplitn`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 30, 20, 60, 50];
/// let mut iter = slice.rsplitn(2, |num| *num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[50][..]));
/// assert_eq!(iter.next(), Some(&[10, 40, 30, 20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rsplitn`]: slice::rsplitn
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitN<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<RSplit<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitN<'a, T, P> {
    #[inline]
    pub(super) fn new(s: RSplit<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitN<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitN").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a predicate
/// function, limited to a given number of splits.
///
/// This struct is created by the [`splitn_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [10, 40, 30, 20, 60, 50];
/// let iter = slice.splitn_mut(2, |num| *num % 3 == 0);
/// ```
///
/// [`splitn_mut`]: slice::splitn_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitNMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<SplitMut<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitNMut<'a, T, P> {
    #[inline]
    pub(super) fn new(s: SplitMut<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitNMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitNMut").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a
/// predicate function, limited to a given number of splits, starting
/// from the end of the slice.
///
/// This struct is created by the [`rsplitn_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [10, 40, 30, 20, 60, 50];
/// let iter = slice.rsplitn_mut(2, |num| *num % 3 == 0);
/// ```
///
/// [`rsplitn_mut`]: slice::rsplitn_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitNMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<RSplitMut<'a, T, P>>,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitNMut<'a, T, P> {
    #[inline]
    pub(super) fn new(s: RSplitMut<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitNMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitNMut").field("inner", &self.inner).finish()
    }
}

forward_iterator! { SplitN: T, &'a [T] }
forward_iterator! { RSplitN: T, &'a [T] }
forward_iterator! { SplitNMut: T, &'a mut [T] }
forward_iterator! { RSplitNMut: T, &'a mut [T] }

/// An iterator over overlapping subslices of length `size`.
///
/// This struct is created by the [`windows`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['r', 'u', 's', 't'];
/// let mut iter = slice.windows(2);
/// assert_eq!(iter.next(), Some(&['r', 'u'][..]));
/// assert_eq!(iter.next(), Some(&['u', 's'][..]));
/// assert_eq!(iter.next(), Some(&['s', 't'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`windows`]: slice::windows
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Windows<'a, T: 'a> {
    v: &'a [T],
    size: NonZero<usize>,
}

impl<'a, T: 'a> Windows<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: NonZero<usize>) -> Self {
        Self { v: slice, size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Windows<'_, T> {
    fn clone(&self) -> Self {
        Windows { v: self.v, size: self.size }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Windows<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.size.get() > self.v.len() {
            None
        } else {
            let ret = Some(&self.v[..self.size.get()]);
            self.v = &self.v[1..];
            ret
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.size.get() > self.v.len() {
            (0, Some(0))
        } else {
            let size = self.v.len() - self.size.get() + 1;
            (size, Some(size))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let size = self.size.get();
        if let Some(rest) = self.v.get(n..)
            && let Some(nth) = rest.get(..size)
        {
            self.v = &rest[1..];
            Some(nth)
        } else {
            // setting length to 0 is cheaper than overwriting the pointer when assigning &[]
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.size.get() > self.v.len() {
            None
        } else {
            let start = self.v.len() - self.size.get();
            Some(&self.v[start..])
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`: there are v.len() - size + 1 windows if size <= v.len(), and none otherwise.
    //@ req *self |-> ?w &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, ?t, w.v) &*& 0 <= idx &*& idx + w.size.get() <= w.v.len();
    //@ ens *self |-> w &*& [q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, result) &*& ref_origin(result as *T) == ref_origin(w.v as *T + idx) &*& result.len() == w.size.get();
    //@ on_unwind_ens false;
    {
        //@ open [_]slice_share::<T>()('a, t, w.v);
        //@ std::num::NonZero_usize_limits(w.size);
        // SAFETY: since the caller guarantees that `i` is in bounds,
        // which means that `i` cannot overflow an `isize`, and the
        // slice created by `from_raw_parts` is a subslice of `self.v`
        // thus is guaranteed to be valid for the lifetime `'a` of `self.v`.
        let p = self.v.as_ptr();
        //@ produce_limits(p);
        //@ subslice_valid::<T>(p, w.v.len(), idx, w.size.get());
        //@ subslice_share::<T>(p, idx, w.size.get());
        //@ produce_type_interp::<T>();
        //@ new_slice_begin::<T>('a, t, p + idx, w.size.get());
        let r = unsafe { from_raw_parts(p.add(idx), self.size.get()) };
        //@ new_slice_end::<T>('a, t, r);
        //@ leak type_interp::<T>();
        r
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Windows<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.nth_back(0)
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = self.v.len().checked_sub(n)
            && let Some(start) = end.checked_sub(self.size.get())
        {
            let res = &self.v[start..end];
            self.v = &self.v[..end - 1];
            Some(res)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for Windows<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for Windows<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for Windows<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Windows<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Windows<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`chunks`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.chunks(2);
/// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
/// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
/// assert_eq!(iter.next(), Some(&['m'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`chunks`]: slice::chunks
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Chunks<'a, T: 'a> {
    v: &'a [T],
    chunk_size: usize,
}

/*@

// Without this, VeriFast generates `false` (a struct with only private fields), and every proof about an owned Chunks is empty.
// Nothing about chunk_size: the safe functions panic if it is 0.
pred<'a, T> <Chunks<'a, T>>.own(t, c) = [_](<[T]>.share)('a, t, c.v);

lem Chunks_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Chunks_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Chunks_own::<'a1, T1>(t, Chunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open Chunks_own::<'a0, T0>(t, v);
    slice_share_subtype::<T0, T1>('a1, v.v);
    close Chunks_own::<'a1, T1>(t, Chunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem Chunks_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(Chunks<'a, T>)) == true &*& Chunks_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& Chunks_own::<'a, T>(t1, v);
{
    open Chunks_own::<'a, T>(t0, v);
    is_Send_slice_ref::<'a, T>();
    slice_share_sync::<T>(t1, v.v);
    close Chunks_own::<'a, T>(t1, v);
}

@*/

impl<'a, T: 'a> Chunks<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Chunks<'_, T> {
    fn clone(&self) -> Self {
        Chunks { v: self.v, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Chunks<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.is_empty() {
            None
        } else {
            let chunksz = cmp::min(self.v.len(), self.chunk_size);
            let (fst, snd) = self.v.split_at(chunksz);
            self.v = snd;
            Some(fst)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            let rest = &self.v[start..];
            let (chunk, rest) = rest.split_at(self.chunk_size.min(rest.len()));
            self.v = rest;
            Some(chunk)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let start = (self.v.len() - 1) / self.chunk_size * self.chunk_size;
            Some(&self.v[start..])
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`: the number of chunks is v.len() / chunk_size, rounded up.
    // `c.v.len() <= usize::MAX` is true of every slice, but VeriFast only knows it after a call of `len`, and `start` is computed before that.
    //@ req *self |-> ?c &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, ?t, c.v) &*& 0 <= idx &*& 0 < c.chunk_size &*& idx * c.chunk_size < c.v.len() &*& c.v.len() <= usize::MAX;
    //@ ens *self |-> c &*& [q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, result) &*& ref_origin(result as *T) == ref_origin(c.v as *T + idx * c.chunk_size) &*& result.len() == chunk_len(c.v.len() - idx * c.chunk_size, c.chunk_size);
    //@ on_unwind_ens false;
    {
        //@ open [_]slice_share::<T>()('a, t, c.v);
        //@ mul_mono_l(0, idx, c.chunk_size);
        let start = idx * self.chunk_size;
        // SAFETY: the caller guarantees that `i` is in bounds,
        // which means that `start` must be in bounds of the
        // underlying `self.v` slice, and we made sure that `len`
        // is also in bounds of `self.v`. Thus, `start` cannot overflow
        // an `isize`, and the slice constructed by `from_raw_parts`
        // is a subslice of `self.v` which is guaranteed to be valid
        // for the lifetime `'a` of `self.v`.
        unsafe {
            let len = cmp::min(self.v.len().unchecked_sub(start), self.chunk_size);
            let p = self.v.as_ptr();
            //@ produce_limits(p);
            //@ subslice_valid::<T>(p, c.v.len(), start, len);
            //@ subslice_share::<T>(p, start, len);
            //@ produce_type_interp::<T>();
            //@ new_slice_begin::<T>('a, t, p + start, len);
            let r = from_raw_parts(p.add(start), len);
            //@ new_slice_end::<T>('a, t, r);
            //@ leak type_interp::<T>();
            r
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Chunks<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <Chunks<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <Chunks<'a, T>>.own(t, c1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    // Panics only on `n % s` with chunk_size 0, and then leaves the iterator as it was.
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> c &*& <Chunks<'a, T>>.own(t, c) &*& c.v.len() != 0 &*& c.chunk_size == 0;
    {
        if self.v.is_empty() {
            //@ close_slice_option_own::<'a, T>(t, std::option::Option::None);
            None
        } else {
            let n = self.v.len();
            //@ produce_limits(n);
            let s = self.chunk_size;
            //@ produce_limits(s);
            let remainder = n % s;
            //@ open Chunks_own::<'a, T>(t, c);
            //@ last_chunk_fits(n, s);
            let chunksz = if remainder != 0 { remainder } else { self.chunk_size };
            // SAFETY: split_at_unchecked requires the argument be less than or
            // equal to the length. This is guaranteed, but subtle: `chunksz`
            // will always either be `self.v.len() % self.chunk_size`, which
            // will always evaluate to strictly less than `self.v.len()` (or
            // panic, in the case that `self.chunk_size` is zero), or it can be
            // `self.chunk_size`, in the case that the length is exactly
            // divisible by the chunk size.
            //
            // While it seems like using `self.chunk_size` in this case could
            // lead to a value greater than `self.v.len()`, it cannot: if
            // `self.chunk_size` were greater than `self.v.len()`, then
            // `self.v.len() % self.chunk_size` would return nonzero (note that
            // in this branch of the `if`, we already know that `self.v` is
            // non-empty).
            let (fst, snd) = unsafe { self.v.split_at_unchecked(self.v.len() - chunksz) };
            self.v = fst;
            //@ assert *self |-> ?c1;
            //@ close Chunks_own::<'a, T>(t, c1);
            //@ close_slice_option_own::<'a, T>(t, std::option::Option::Some(snd));
            Some(snd)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + (self.v.len() - start).min(self.chunk_size);
            let nth_back = &self.v[start..end];
            self.v = &self.v[..start];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for Chunks<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for Chunks<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for Chunks<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Chunks<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Chunks<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`chunks_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.chunks_mut(2);
/// ```
///
/// [`chunks_mut`]: slice::chunks_mut
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

/*@

// Without this it would be `false`, as for Chunks.
pred<'a, T> <ChunksMut<'a, T>>.own(t, c) = mut_rest::<'a, T>(t, c.v as *T, c.v.len()) &*& 0 < c.chunk_size; // `chunks_mut` asserts it; `size_hint` divides by it

// What `size_hint` returns, and that it does not panic (it divides by the chunk size), for `len` (see iter_len.rsspec).
pred<'a, T> <ChunksMut<'a, T>>.exact_len(c, n) = 0 < c.chunk_size &*& n == chunks_up(c.v.len(), c.chunk_size);
pred<'a, T> <ChunksMut<'a, T>>.len_limits(c) = 0 <= c.v.len() &*& c.v.len() <= usize::MAX;

lem ChunksMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& ChunksMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& ChunksMut_own::<'a1, T>(t, ChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
{
    open ChunksMut_own::<'a0, T>(t, v);
    mut_rest_mono::<'a0, 'a1, T>(v.v as *T);
    upcast_usize(v.chunk_size);
    close ChunksMut_own::<'a1, T>(t, ChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
}

lem ChunksMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& ChunksMut_own::<'a, T>(?t0, ?v) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& ChunksMut_own::<'a, T>(t1, v);
{
    open ChunksMut_own::<'a, T>(t0, v);
    mut_rest_send::<'a, T>(t1, v.v as *T);
    close ChunksMut_own::<'a, T>(t1, v);
}

@*/

impl<'a, T: 'a> ChunksMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size, _marker: PhantomData }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for ChunksMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ChunksMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <ChunksMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // Nothing here panics: `<*mut [T]>::split_at_mut` panics only if mid > len (see ../../TRUSTED-BASE.md), and here mid <= len.
    //@ on_unwind_ens false;
    {
        if self.v.is_empty() {
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            let sz = cmp::min(self.v.len(), self.chunk_size);
            //@ produce_limits(sz);
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, sz);
            //@ close ChunksMut_own::<'a, T>(t, c);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(sz) };
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_take::<'a, T>(c.v as *T, sz);
            self.v = tail;
            //@ assert *self |-> ?c1;
            //@ close ChunksMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, head as *T, sz);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *head };
            //@ lend_part_end::<'a, T>(t, head as *T, sz, r);
            Some(r)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ChunksMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <ChunksMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // As for `next`: both calls of `split_at_mut` have mid <= len, so nothing here panics.
    //@ on_unwind_ens false;
    {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            //@ produce_limits(start);
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, start);
            //@ close ChunksMut_own::<'a, T>(t, c);
            // SAFETY: `start < self.v.len()` ensures this is in bounds
            let (_, rest) = unsafe { self.v.split_at_mut(start) };
            let sz = self.chunk_size.min(rest.len());
            //@ produce_limits(sz);
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, start + sz);
            //@ close ChunksMut_own::<'a, T>(t, c);
            //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
            //@ mul_mono_l(sz, start + sz, std::mem::size_of::<T>());
            // SAFETY: `.min(rest.len()` ensures this is in bounds
            let (chunk, rest) = unsafe { rest.split_at_mut(sz) };
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_take::<'a, T>(c.v as *T, start);
            //@ leak mut_part::<'a, T>(t, c.v as *T, start);
            //@ mut_rest_take::<'a, T>(c.v as *T + start, sz);
            self.v = rest;
            //@ assert *self |-> ?c1;
            //@ close ChunksMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, chunk as *T, sz);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *chunk };
            //@ lend_part_end::<'a, T>(t, chunk as *T, sz, r);
            Some(r)
        } else {
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ assert *self |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close ChunksMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let start = (self.v.len() - 1) / self.chunk_size * self.chunk_size;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *self.v.get_unchecked_mut(start..) })
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`, as for `Chunks`. The caller also hands over the borrow of the elements of this chunk, so it cannot ask for the same chunk twice.
    /*@
    req thread_token(?t) &*& *self |-> ?c &*& slice_ptr_valid::<T>(c.v as *T, c.v.len()) == true &*& 0 <= idx &*& 0 < c.chunk_size &*&
        idx * c.chunk_size < c.v.len() &*& c.v.len() <= usize::MAX &*&
        [?q]lifetime_token('a) &*& full_borrow('a, slice_elems_fbc::<T>(t, c.v as *T + idx * c.chunk_size, chunk_len(c.v.len() - idx * c.chunk_size, c.chunk_size)));
    @*/
    /*@
    ens thread_token(t) &*& *self |-> c &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        (result as *T as pointer).address == ((c.v as *T + idx * c.chunk_size) as pointer).address &*& result.len() == chunk_len(c.v.len() - idx * c.chunk_size, c.chunk_size);
    @*/
    //@ on_unwind_ens false;
    {
        //@ mul_mono_l(0, idx, c.chunk_size);
        let start = idx * self.chunk_size;
        // SAFETY: see comments for `Chunks::__iterator_get_unchecked` and `self.v`.
        //
        // Also note that the caller also guarantees that we're never called
        // with the same index again, and that no other methods that will
        // access this subslice are called, so it is valid for the returned
        // slice to be mutable.
        unsafe {
            let len = cmp::min(self.v.len().unchecked_sub(start), self.chunk_size);
            let p = self.v.as_mut_ptr();
            //@ produce_limits(p);
            //@ subslice_valid::<T>(p, c.v.len(), start, len);
            //@ lend_slice_begin::<'a, T>(t, p + start, len);
            let r = from_raw_parts_mut(p.add(start), len);
            //@ lend_new_slice_end::<'a, T>(t, p + start, len, r as *[T]);
            r
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for ChunksMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    // Asks only for the last chunk (see mut_end), and 0 < chunk_size. The safety_proof shows that whoever owns the whole iterator can call it too.
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& 0 < c.chunk_size &*&
        if c.v.len() == 0 { true } else { mut_end::<'a, T>(t, c.v as *T, c.v.len(), last_len(c.v.len(), c.chunk_size)) };
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <std::option::Option<&'a mut [T]>>.own(t, result) &*&
        match result {
            Option::None => c.v.len() == 0 &*& c1 == c,
            Option::Some(r) =>
                0 < c.v.len() &*& 0 < c.chunk_size &*& c1.chunk_size == c.chunk_size &*& c1.v as *T == c.v as *T &*&
                0 <= c1.v.len() &*& c1.v.len() == c.v.len() - last_len(c.v.len(), c.chunk_size) &*&
                r.len() == last_len(c.v.len(), c.chunk_size) &*& (r as *T as pointer).address == ((c.v as *T + c1.v.len()) as pointer).address
        };
    @*/
    // Never panics: `n % s` divides by chunk_size, which is not 0.
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert *self |-> ?c;
        open ChunksMut_own::<'a, T>(_t, c);
        mut_rest_len::<'a, T>(c.v as *T);
        if c.v.len() != 0 {
            last_chunk_fits(c.v.len(), c.chunk_size);
            mut_rest_to_end::<'a, T>(c.v as *T, last_len(c.v.len(), c.chunk_size));
        }
        let r = call();
        assert *self |-> ?c1;
        close ChunksMut_own::<'a, T>(_t, c1);
    }
    @*/
    {
        if self.v.is_empty() {
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            let n = self.v.len();
            //@ produce_limits(n);
            let s = self.chunk_size;
            //@ produce_limits(s);
            let remainder = n % s;
            //@ last_chunk_fits(n, s);
            let sz = if remainder != 0 { remainder } else { self.chunk_size };
            let len = self.v.len();
            //@ open mut_end::<'a, T>(t, c.v as *T, n, sz);
            //@ subslice_valid::<T>(c.v as *T, n, n - sz, sz);
            // SAFETY: Similar to `Chunks::next_back`
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(len - sz) };
            self.v = head;
            //@ lend_part_begin::<'a, T>(t, tail as *T, sz);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *tail };
            //@ lend_part_end::<'a, T>(t, tail as *T, sz, r);
            Some(r)
        }
    }

    #[inline]
    fn nth_back<'b>(&'b mut self, n: usize) -> Option<Self::Item>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& *self |-> ?c &*& <ChunksMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [qb]lifetime_token('b) &*& *self |-> ?c1 &*& <ChunksMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // Nothing here panics: `self.len()` does not, as the chunk size is not 0 (iter_len.rsspec), and both calls of `split_at_mut` have mid <= len.
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open_full_borrow(_q_b/2, 'b, ChunksMut_full_borrow_content::<'a, T>(_t, self));
        open ChunksMut_full_borrow_content::<'a, T>(_t, self)();
        let result = call();
        close ChunksMut_full_borrow_content::<'a, T>(_t, self)();
        close_full_borrow(ChunksMut_full_borrow_content::<'a, T>(_t, self));
        leak full_borrow('b, ChunksMut_full_borrow_content::<'a, T>(_t, self));
    }
    @*/
    {
        // `self.len()` is the `len` of `&'b mut Self` (see iter_len.rsspec). MIR doesn't say that it's 'b. VeriFast takes a lifetime whose token it sees.
        // The token of 'a stays aside until the `split_at_mut` calls are done.
        //@ open ChunksMut_own::<'a, T>(t, c); // for 0 < chunk_size
        //@ close ChunksMut_own::<'a, T>(t, c);
        //@ close token_aside('a, q);
        //@ close <ChunksMut<'a, T>>.exact_len(c, chunks_up(c.v.len(), c.chunk_size));
        //@ let me = self; // `self.len()` borrows the variable `self`, so `*self` can't be used in an assertion
        let len = self.len();
        //@ open <ChunksMut<'a, T>>.len_limits(c);
        //@ produce_limits(len);
        //@ produce_limits(n);
        if n < len {
            //@ let l = c.v.len();
            let k = len - 1 - n;
            let s = self.chunk_size;
            //@ produce_limits(s);
            //@ chunks_up_index(l, s, k);
            let start = k * s;
            let end = match start.checked_add(self.chunk_size) {
                Some(res) => cmp::min(self.v.len(), res),
                None => self.v.len(),
            };
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, end);
            //@ mut_rest_facts::<'a, T>(c.v as *T, start);
            //@ close ChunksMut_own::<'a, T>(t, c);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (temp, _tail) = unsafe { self.v.split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            //@ open token_aside('a, q);
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_take::<'a, T>(c.v as *T, end);
            //@ leak mut_rest::<'a, T>(t, c.v as *T + end, l - end);
            //@ mut_part_split::<'a, T>(c.v as *T, start);
            //@ mut_rest_close::<'a, T>(c.v as *T);
            self.v = head;
            //@ assert *me |-> ?c1;
            //@ close ChunksMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, nth_back as *T, end - start);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ lend_part_end::<'a, T>(t, nth_back as *T, end - start, r);
            Some(r)
        } else {
            //@ open token_aside('a, q);
            //@ open ChunksMut_own::<'a, T>(t, c);
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ assert *me |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close ChunksMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for ChunksMut<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksMut<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for ChunksMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T> Send for ChunksMut<'_, T> where T: Send {}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T> Sync for ChunksMut<'_, T> where T: Sync {}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last
/// up to `chunk_size-1` elements will be omitted but can be retrieved from
/// the [`remainder`] function from the iterator.
///
/// This struct is created by the [`chunks_exact`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.chunks_exact(2);
/// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
/// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`chunks_exact`]: slice::chunks_exact
/// [`remainder`]: ChunksExact::remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "chunks_exact", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksExact<'a, T: 'a> {
    v: &'a [T],
    rem: &'a [T],
    chunk_size: usize,
}

/*@

// As for Chunks: without this it would be `false`.
pred<'a, T> <ChunksExact<'a, T>>.own(t, c) = [_](<[T]>.share)('a, t, c.v) &*& [_](<[T]>.share)('a, t, c.rem);

lem ChunksExact_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& ChunksExact_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& ChunksExact_own::<'a1, T1>(t, ChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open ChunksExact_own::<'a0, T0>(t, v);
    slice_share_subtype::<T0, T1>('a1, v.v);
    slice_share_subtype::<T0, T1>('a1, v.rem);
    close ChunksExact_own::<'a1, T1>(t, ChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem ChunksExact_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(ChunksExact<'a, T>)) == true &*& ChunksExact_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& ChunksExact_own::<'a, T>(t1, v);
{
    open ChunksExact_own::<'a, T>(t0, v);
    is_Send_slice_ref::<'a, T>();
    slice_share_sync::<T>(t1, v.v);
    slice_share_sync::<T>(t1, v.rem);
    close ChunksExact_own::<'a, T>(t1, v);
}

@*/

impl<'a, T> ChunksExact<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, slice);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <ChunksExact<'a, T>>.own(t, result);
    // Panics only on `n % chunk_size` with chunk_size 0.
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& chunk_size == 0;
    {
        let n = slice.len();
        //@ produce_limits(n);
        let rem = n % chunk_size;
        //@ div_rem_nonneg(n, chunk_size);
        //@ if n < chunk_size { div_rem_nonneg_unique(n, chunk_size, 0, n); }
        let fst_len = slice.len() - rem;
        // SAFETY: 0 <= fst_len <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_unchecked(fst_len) };
        let r = Self { v: fst, rem: snd, chunk_size };
        //@ close ChunksExact_own::<'a, T>(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    ///
    /// # Example
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.chunks_exact(2);
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), None);
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// ```
    #[must_use]
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    pub fn remainder(&self) -> &'a [T] {
        self.rem
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> Clone for ChunksExact<'_, T> {
    fn clone(&self) -> Self {
        ChunksExact { v: self.v, rem: self.rem, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> Iterator for ChunksExact<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        self.v.split_at_checked(self.chunk_size).map(|(chunk, rest)| {
            self.v = rest;
            chunk
        })
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            self.v = &self.v[start..];
            self.next()
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`: the number of chunks is v.len() / chunk_size. For `c.v.len() <= usize::MAX`, see `Chunks`.
    //@ req *self |-> ?c &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, ?t, c.v) &*& 0 <= idx &*& 0 < c.chunk_size &*& idx * c.chunk_size + c.chunk_size <= c.v.len() &*& c.v.len() <= usize::MAX;
    //@ ens *self |-> c &*& [q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, result) &*& ref_origin(result as *T) == ref_origin(c.v as *T + idx * c.chunk_size) &*& result.len() == c.chunk_size;
    //@ on_unwind_ens false;
    {
        //@ open [_]slice_share::<T>()('a, t, c.v);
        //@ mul_mono_l(0, idx, c.chunk_size);
        let start = idx * self.chunk_size;
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        let p = self.v.as_ptr();
        //@ produce_limits(p);
        //@ subslice_valid::<T>(p, c.v.len(), start, c.chunk_size);
        //@ subslice_share::<T>(p, start, c.chunk_size);
        //@ produce_type_interp::<T>();
        //@ new_slice_begin::<T>('a, t, p + start, c.chunk_size);
        let r = unsafe { from_raw_parts(p.add(start), self.chunk_size) };
        //@ new_slice_end::<T>('a, t, r);
        //@ leak type_interp::<T>();
        r
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for ChunksExact<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.v.len() - self.chunk_size);
            self.v = fst;
            Some(snd)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + self.chunk_size;
            let nth_back = &self.v[start..end];
            self.v = &self.v[..start];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> ExactSizeIterator for ChunksExact<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksExact<'_, T> {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> FusedIterator for ChunksExact<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksExact<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksExact<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last up to
/// `chunk_size-1` elements will be omitted but can be retrieved from the
/// [`into_remainder`] function from the iterator.
///
/// This struct is created by the [`chunks_exact_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.chunks_exact_mut(2);
/// ```
///
/// [`chunks_exact_mut`]: slice::chunks_exact_mut
/// [`into_remainder`]: ChunksExactMut::into_remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "chunks_exact", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksExactMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    rem: &'a mut [T], // The iterator never yields from here, so this can be unique
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

/*@

// Without this it would be `false`, as for Chunks.
pred<'a, T> <ChunksExactMut<'a, T>>.own(t, c) =
    mut_rest::<'a, T>(t, c.v as *T, c.v.len()) &*& mut_part::<'a, T>(t, c.rem as *T, c.rem.len()) &*& 0 < c.chunk_size &*& // `new` divides by it
    c.v.len() % c.chunk_size == 0; // the part still iterated is whole chunks

pred<'a, T> <ChunksExactMut<'a, T>>.exact_len(c, n) = 0 < c.chunk_size &*& n == chunks_down(c.v.len(), c.chunk_size);
pred<'a, T> <ChunksExactMut<'a, T>>.len_limits(c) = 0 <= c.v.len() &*& c.v.len() <= usize::MAX;

lem ChunksExactMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& ChunksExactMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& ChunksExactMut_own::<'a1, T>(t, ChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
{
    open ChunksExactMut_own::<'a0, T>(t, v);
    mut_rest_mono::<'a0, 'a1, T>(v.v as *T);
    mut_part_mono::<'a0, 'a1, T>(v.rem as *T);
    upcast_usize(v.chunk_size);
    close ChunksExactMut_own::<'a1, T>(t, ChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
}

lem ChunksExactMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& ChunksExactMut_own::<'a, T>(?t0, ?v) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& ChunksExactMut_own::<'a, T>(t1, v);
{
    open ChunksExactMut_own::<'a, T>(t0, v);
    mut_rest_send::<'a, T>(t1, v.v as *T);
    mut_part_send::<'a, T>(t1, v.rem as *T);
    close ChunksExactMut_own::<'a, T>(t1, v);
}

@*/

impl<'a, T> ChunksExactMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice));
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <ChunksExactMut<'a, T>>.own(t, result) &*& chunk_size != 0;
    // Panics only on `n % chunk_size` with chunk_size 0, and then the borrow of the slice is as it was.
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice)) &*& chunk_size == 0;
    /*@
    safety_proof {
        let r = call();
        // Only after a panic: then nothing is left to use the borrow.
        if chunk_size == 0 { leak full_borrow('a, <[T]>.full_borrow_content(_t, slice)); }
    }
    @*/
    {
        // As in `IterMut::new`, the borrow is open during the calls of `len`. It is closed while `%` runs, which panics if chunk_size is 0.
        //@ open_full_borrow(q, 'a, <[T]>.full_borrow_content(t, slice));
        //@ open slice_full_borrow_content::<T>(t, slice)();
        let n = slice.len();
        //@ produce_limits(n);
        //@ close slice_full_borrow_content::<T>(t, slice)();
        //@ close_full_borrow(<[T]>.full_borrow_content(t, slice));
        let rem = n % chunk_size;
        //@ div_rem_nonneg(n, chunk_size);
        //@ if n < chunk_size { div_rem_nonneg_unique(n, chunk_size, 0, n); }
        //@ open_full_borrow(q, 'a, <[T]>.full_borrow_content(t, slice));
        //@ open slice_full_borrow_content::<T>(t, slice)();
        let fst_len = slice.len() - rem;
        //@ close slice_full_borrow_content::<T>(t, slice)();
        //@ close_full_borrow(<[T]>.full_borrow_content(t, slice));
        // SAFETY: 0 <= fst_len <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(fst_len) };
        //@ slice_borrow_to_mut_part::<'a, T>(t, fst);
        //@ slice_borrow_to_mut_part::<'a, T>(t, snd);
        //@ mut_rest_close::<'a, T>(fst as *T);
        //@ produce_limits(chunk_size);
        let r = Self { v: fst, rem: snd, chunk_size, _marker: PhantomData };
        //@ chunks_exact_split_is_whole_chunks(n, chunk_size);
        //@ close ChunksExactMut_own::<'a, T>(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    pub fn into_remainder(self) -> &'a mut [T] {
        self.rem
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> Iterator for ChunksExactMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ChunksExactMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <ChunksExactMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open ChunksExactMut_own::<'a, T>(t, c);
        //@ let l = c.v.len();
        //@ mut_rest_to_part::<'a, T>(c.v as *T);
        //@ lend_part_begin::<'a, T>(t, c.v as *T, l);
        // SAFETY: we have `&mut self`, so are allowed to temporarily materialize a mut slice
        // VERIFIED: the closure of `map` written out, as the refinement checker inlines it: the capture `&mut self.v`, the tuple, and the
        // reborrow of the result.
        let s = unsafe { &mut *self.v };
        //@ lend_new_slice_end::<'a, T>(t, c.v as *T, l, s as *[T]);
        let o = s.split_at_mut_checked(self.chunk_size);
        //@ points_to_limits(&(*self).v);
        let r = {
            let v = &mut self.v;
            match o {
                None => {
                    // l < chunk_size and l is whole chunks, so l == 0: nothing is left, as before.
                    //@ div_rem_nonneg_unique(l, c.chunk_size, 0, l);
                    //@ leak full_borrow(_, _);
                    //@ close mut_rest::<'a, T>(t, c.v as *T, 0);
                    //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
                    None
                }
                Some(x) => {
                    let (chunk, rest) = x;
                    //@ slice_borrow_to_mut_part::<'a, T>(t, rest);
                    //@ mut_rest_close::<'a, T>(rest as *T);
                    *v = rest;
                    //@ chunks_exact_next_back_keeps_whole_chunks(l, c.chunk_size);
                    let ch = &mut *chunk;
                    //@ close_ref_mut_own::<'a, [T]>(t, ch);
                    //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::Some(ch));
                    let r = Some(ch);
                    r
                }
            }
        };
        //@ assert *self |-> ?c1;
        //@ close ChunksExactMut_own::<'a, T>(t, c1);
        r
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ChunksExactMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <ChunksExactMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open ChunksExactMut_own::<'a, T>(t, c);
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            //@ produce_limits(start);
            //@ let l = c.v.len();
            //@ mut_rest_take::<'a, T>(c.v as *T, start);
            //@ leak mut_part::<'a, T>(t, c.v as *T, start);
            // SAFETY: `start < self.v.len()`
            self.v = unsafe { self.v.split_at_mut(start).1 };
            //@ chunks_exact_nth_rest_is_whole_chunks(l, c.chunk_size, n);
            //@ assert *self |-> ?c0;
            //@ close ChunksExactMut_own::<'a, T>(t, c0);
            let r = self.next();
            //@ end_ref_mut_::<ChunksExactMut<'a, T>>();
            r
        } else {
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ div_rem_nonneg_unique(0, c.chunk_size, 0, 0);
            //@ assert *self |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close ChunksExactMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`, as for `ChunksExact`: chunk `idx` starts at idx * chunk_size and has chunk_size elements. The caller also hands over the borrow of the
    // elements of this chunk, so it cannot ask for the same chunk twice.
    /*@
    req thread_token(?t) &*& *self |-> ?c &*& slice_ptr_valid::<T>(c.v as *T, c.v.len()) == true &*& 0 <= idx &*& 0 < c.chunk_size &*&
        idx * c.chunk_size + c.chunk_size <= c.v.len() &*& c.v.len() <= usize::MAX &*&
        [?q]lifetime_token('a) &*& full_borrow('a, slice_elems_fbc::<T>(t, c.v as *T + idx * c.chunk_size, c.chunk_size));
    @*/
    /*@
    ens thread_token(t) &*& *self |-> c &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        (result as *T as pointer).address == ((c.v as *T + idx * c.chunk_size) as pointer).address &*& result.len() == c.chunk_size;
    @*/
    //@ on_unwind_ens false;
    {
        // idx * chunk_size + chunk_size <= v.len() <= usize::MAX, so the product cannot overflow. (`c.v.len() <= usize::MAX` is in the contract, as for `ChunksMut`.)
        //@ mul_mono_l(0, idx, c.chunk_size);
        let start = idx * self.chunk_size;
        // SAFETY: see comments for `Chunks::__iterator_get_unchecked` and `self.v`.
        let p = self.v.as_mut_ptr();
        //@ produce_limits(p);
        //@ subslice_valid::<T>(p, c.v.len(), start, c.chunk_size);
        //@ lend_slice_begin::<'a, T>(t, p + start, c.chunk_size);
        let r = unsafe { from_raw_parts_mut(p.add(start), self.chunk_size) };
        //@ lend_new_slice_end::<'a, T>(t, p + start, c.chunk_size, r as *[T]);
        r
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for ChunksExactMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    // As for ChunksMut: asks only for the last chunk.
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*&
        if c.v.len() < c.chunk_size { true } else { mut_end::<'a, T>(t, c.v as *T, c.v.len(), c.chunk_size) };
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <std::option::Option<&'a mut [T]>>.own(t, result) &*&
        match result {
            Option::None => c.v.len() < c.chunk_size &*& c1 == c,
            Option::Some(r) =>
                c.chunk_size <= c.v.len() &*& c1.chunk_size == c.chunk_size &*& c1.rem == c.rem &*& c1.v as *T == c.v as *T &*& c1.v.len() == c.v.len() - c.chunk_size &*&
                r.len() == c.chunk_size &*& (r as *T as pointer).address == ((c.v as *T + c1.v.len()) as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert *self |-> ?c;
        open ChunksExactMut_own::<'a, T>(_t, c);
        if c.chunk_size <= c.v.len() { mut_rest_to_end::<'a, T>(c.v as *T, c.chunk_size); }
        let r = call();
        assert *self |-> ?c1;
        if c.chunk_size <= c.v.len() { chunks_exact_next_back_keeps_whole_chunks(c.v.len(), c.chunk_size); }
        close ChunksExactMut_own::<'a, T>(_t, c1);
    }
    @*/
    {
        let n = self.v.len();
        //@ produce_limits(n);
        let s = self.chunk_size;
        //@ produce_limits(s);
        if n < s {
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            //@ open mut_end::<'a, T>(t, c.v as *T, n, s);
            //@ subslice_valid::<T>(c.v as *T, n, n - s, s);
            // SAFETY: This subtraction is inbounds because of the check above
            let (head, tail) = unsafe { self.v.split_at_mut(self.v.len() - self.chunk_size) };
            self.v = head;
            //@ lend_part_begin::<'a, T>(t, tail as *T, s);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *tail };
            //@ lend_part_end::<'a, T>(t, tail as *T, s, r);
            Some(r)
        }
    }

    #[inline]
    fn nth_back<'b>(&'b mut self, n: usize) -> Option<Self::Item>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& *self |-> ?c &*& <ChunksExactMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [qb]lifetime_token('b) &*& *self |-> ?c1 &*& <ChunksExactMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // As for ChunksMut, nothing here panics.
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open_full_borrow(_q_b/2, 'b, ChunksExactMut_full_borrow_content::<'a, T>(_t, self));
        open ChunksExactMut_full_borrow_content::<'a, T>(_t, self)();
        let result = call();
        close ChunksExactMut_full_borrow_content::<'a, T>(_t, self)();
        close_full_borrow(ChunksExactMut_full_borrow_content::<'a, T>(_t, self));
        leak full_borrow('b, ChunksExactMut_full_borrow_content::<'a, T>(_t, self));
    }
    @*/
    {
        // As for ChunksMut. The iterator's `own` stays closed across `self.len()`.
        //@ open ChunksExactMut_own::<'a, T>(t, c); // for 0 < chunk_size
        //@ close ChunksExactMut_own::<'a, T>(t, c);
        //@ close token_aside('a, q);
        //@ close <ChunksExactMut<'a, T>>.exact_len(c, chunks_down(c.v.len(), c.chunk_size));
        //@ let me = self;
        let len = self.len();
        //@ open <ChunksExactMut<'a, T>>.len_limits(c);
        //@ open token_aside('a, q);
        //@ open ChunksExactMut_own::<'a, T>(t, c);
        //@ produce_limits(len);
        //@ produce_limits(n);
        if n < len {
            //@ let l = c.v.len();
            let k = len - 1 - n;
            let s = self.chunk_size;
            //@ produce_limits(s);
            //@ chunks_down_index(l, s, k);
            let start = k * s;
            let end = start + self.chunk_size;
            //@ mut_rest_take::<'a, T>(c.v as *T, end);
            //@ leak mut_rest::<'a, T>(t, c.v as *T + end, l - end);
            //@ mut_part_split::<'a, T>(c.v as *T, start);
            //@ mut_rest_close::<'a, T>(c.v as *T);
            //@ points_to_limits(&(*me).v); // for `&mut self.v`
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (temp, _tail) = unsafe { mem::replace(&mut self.v, &mut []).split_at_mut(end) };
            //@ end_ref_mut_::<*[T]>();
            //@ close ChunksExactMut_v::<'a, T>(me, _);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            self.v = head;
            //@ chunks_exact_nth_back_rest_is_whole_chunks(l, s, n);
            //@ mul_subst(k, l / s - 1 - n, s);
            //@ assert *me |-> ?c1;
            //@ close ChunksExactMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, nth_back as *T, s);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ lend_part_end::<'a, T>(t, nth_back as *T, s, r);
            Some(r)
        } else {
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ chunks_exact_nth_back_rest_is_whole_chunks(c.v.len(), c.chunk_size, n);
            //@ assert *me |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close ChunksExactMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> ExactSizeIterator for ChunksExactMut<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksExactMut<'_, T> {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> FusedIterator for ChunksExactMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksExactMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksExactMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
unsafe impl<T> Send for ChunksExactMut<'_, T> where T: Send {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
unsafe impl<T> Sync for ChunksExactMut<'_, T> where T: Sync {}

/// A windowed iterator over a slice in overlapping chunks (`N` elements at a
/// time), starting at the beginning of the slice
///
/// This struct is created by the [`array_windows`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [0, 1, 2, 3];
/// let mut iter = slice.array_windows::<2>();
/// assert_eq!(iter.next(), Some(&[0, 1]));
/// assert_eq!(iter.next(), Some(&[1, 2]));
/// assert_eq!(iter.next(), Some(&[2, 3]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`array_windows`]: slice::array_windows
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "array_windows", since = "1.94.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ArrayWindows<'a, T: 'a, const N: usize> {
    v: &'a [T],
}

/*@

// As for Chunks: without this it would be `false`.
// 1 <= N: `next_back` computes `len - 1` if there are N elements. `new` doesn't check N, and has no contract here. Its only caller,
// `[T]::array_windows` (slice/mod.rs), panics if N == 0 before it calls `new`.
pred<'a, T, N> <ArrayWindows<'a, T, N>>.own(t, c) = [_](<[T]>.share)('a, t, c.v) &*& 1 <= int_of_const(typeid(N));

lem ArrayWindows_own_mono<'a0, 'a1, T0, T1, N: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& ArrayWindows_own::<'a0, T0, N>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& ArrayWindows_own::<'a1, T1, N>(t, ArrayWindows::<'a1, T1, N> { v: v.v as *[T1] });
{
    open ArrayWindows_own::<'a0, T0, N>(t, v);
    slice_share_subtype::<T0, T1>('a1, v.v);
    close ArrayWindows_own::<'a1, T1, N>(t, ArrayWindows::<'a1, T1, N> { v: v.v as *[T1] });
}

lem ArrayWindows_send<'a, T, N: ?Sized>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(ArrayWindows<'a, T, N>)) == true &*& ArrayWindows_own::<'a, T, N>(?t0, ?v);
    ens type_interp::<T>() &*& ArrayWindows_own::<'a, T, N>(t1, v);
{
    open ArrayWindows_own::<'a, T, N>(t0, v);
    is_Send_slice_ref::<'a, T>();
    slice_share_sync::<T>(t1, v.v);
    close ArrayWindows_own::<'a, T, N>(t1, v);
}

// What an Option of a `&'a [T; N]` owns (from Challenge 17's proof).
lem close_array_ref_option_own<'a, T, N: ?Sized>(t: thread_id_t, o: std::option::Option<&'a [T; N]>)
    req match o { Option::None => true, Option::Some(r) => [_](<[T; N]>.share)('a, t, r) };
    ens <std::option::Option<&'a [T; N]>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => { close Shared_ref_own::<'a, [T; N]>()(t, r); }
    }
    close std::option::Option_own::<&'a [T; N]>(t, o);
}

@*/

impl<'a, T: 'a, const N: usize> ArrayWindows<'a, T, N> {
    #[inline]
    pub(super) const fn new(slice: &'a [T]) -> Self {
        Self { v: slice }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> Clone for ArrayWindows<'_, T, N> {
    fn clone(&self) -> Self {
        Self { v: self.v }
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<'a, T, const N: usize> Iterator for ArrayWindows<'a, T, N> {
    type Item = &'a [T; N];

    #[inline]
    fn next(&mut self) -> Option<Self::Item>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ArrayWindows<'a, T, N>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <ArrayWindows<'a, T, N>>.own(t, c1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    // Nothing here panics: `&v[1..]` panics only if v is empty (see ../../TRUSTED-BASE.md), and here v has at least N >= 1 elements.
    //@ on_unwind_ens false;
    {
        //@ open ArrayWindows_own::<'a, T, N>(t, c);
        let ret = self.v.first_chunk();
        if ret.is_some() {
            //@ close std::slice::whole_slice::<T>(c.v, std::slice::SharedPart('a, t, q));
            //@ close ArrayWindows_own::<'a, T, N>(t, c);
            self.v = &self.v[1..];
            //@ leak ArrayWindows_own::<'a, T, N>(t, c);
        }
        //@ assert *self |-> ?c1;
        //@ close ArrayWindows_own::<'a, T, N>(t, c1);
        //@ close_array_ref_option_own::<'a, T, N>(t, ret);
        ret
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let size = self.v.len().saturating_sub(N - 1);
        (size, Some(size))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ArrayWindows<'a, T, N>>.own(t, c);
    // `self.next()` is checked against the contract of the trait method, which may unwind. On both paths the reborrow of `*self`
    // for that call is ended only in the safety_proof (VeriFast runs no ghost code on the path after a panic): there `*self` is back.
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& ref_mut_end_token::<ArrayWindows<'a, T, N>>(?p, self) &*& *p |-> ?c1 &*& <ArrayWindows<'a, T, N>>.own(t, c1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& ref_mut_end_token::<ArrayWindows<'a, T, N>>(?p, self) &*& *p |-> ?c1 &*& <ArrayWindows<'a, T, N>>.own(t, c1);
    /*@
    safety_proof {
        let r = call();
        end_ref_mut_::<ArrayWindows<'a, T, N>>();
    }
    @*/
    {
        //@ open ArrayWindows_own::<'a, T, N>(t, c);
        let idx = n.min(self.v.len());
        //@ close std::slice::whole_slice::<T>(c.v, std::slice::SharedPart('a, t, q));
        self.v = &self.v[idx..];
        //@ assert *self |-> ?c0;
        //@ close ArrayWindows_own::<'a, T, N>(t, c0);
        let r = self.next();
        r
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        self.v.last_chunk()
    }

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // No contract, not proved: VeriFast has no specification of `<*const T>::cast_array`, and cannot read one (see README.md, "What is not proved").
    {
        // SAFETY: since the caller guarantees that `idx` is in bounds,
        // which means that `idx` cannot overflow an `isize`, and the
        // "slice" created by `cast_array` is a subslice of `self.v`
        // thus is guaranteed to be valid for the lifetime `'a` of `self.v`.
        unsafe { &*self.v.as_ptr().add(idx).cast_array() }
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<'a, T, const N: usize> DoubleEndedIterator for ArrayWindows<'a, T, N> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T; N]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ArrayWindows<'a, T, N>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <ArrayWindows<'a, T, N>>.own(t, c1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    // Nothing here panics: `&v[..len - 1]` panics only if the end is past the length (see ../../TRUSTED-BASE.md), and here it is not.
    //@ on_unwind_ens false;
    {
        //@ open ArrayWindows_own::<'a, T, N>(t, c);
        let ret = self.v.last_chunk();
        if ret.is_some() {
            //@ close std::slice::whole_slice::<T>(c.v, std::slice::SharedPart('a, t, q));
            //@ close ArrayWindows_own::<'a, T, N>(t, c);
            self.v = &self.v[..{
                let len = self.v.len();
                //@ produce_limits(len);
                len - 1
            }];
            //@ leak ArrayWindows_own::<'a, T, N>(t, c);
        }
        //@ assert *self |-> ?c1;
        //@ close ArrayWindows_own::<'a, T, N>(t, c1);
        //@ close_array_ref_option_own::<'a, T, N>(t, ret);
        ret
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<&'a [T; N]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <ArrayWindows<'a, T, N>>.own(t, c);
    // `self.next_back()` is checked against the contract of the trait method, which may unwind. On both paths the reborrow of `*self`
    // for that call is ended only in the safety_proof (VeriFast runs no ghost code on the path after a panic): there `*self` is back.
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& ref_mut_end_token::<ArrayWindows<'a, T, N>>(?p, self) &*& *p |-> ?c1 &*& <ArrayWindows<'a, T, N>>.own(t, c1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& ref_mut_end_token::<ArrayWindows<'a, T, N>>(?p, self) &*& *p |-> ?c1 &*& <ArrayWindows<'a, T, N>>.own(t, c1);
    /*@
    safety_proof {
        let r = call();
        end_ref_mut_::<ArrayWindows<'a, T, N>>();
    }
    @*/
    {
        //@ open ArrayWindows_own::<'a, T, N>(t, c);
        // idx <= len, so `&v[..idx]` below cannot panic (it panics only if idx > len, see ../../TRUSTED-BASE.md).
        let idx = {
            let len = self.v.len();
            //@ produce_limits(len);
            len
        }.saturating_sub(n);
        //@ produce_limits(n);
        //@ close std::slice::whole_slice::<T>(c.v, std::slice::SharedPart('a, t, q));
        self.v = &self.v[..idx];
        //@ assert *self |-> ?c0;
        //@ close ArrayWindows_own::<'a, T, N>(t, c0);
        let r = self.next_back();
        r
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> ExactSizeIterator for ArrayWindows<'_, T, N> {
    fn is_empty(&self) -> bool {
        self.v.len() < N
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T, const N: usize> TrustedLen for ArrayWindows<'_, T, N> {}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> FusedIterator for ArrayWindows<'_, T, N> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T, const N: usize> TrustedRandomAccess for ArrayWindows<'_, T, N> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T, const N: usize> TrustedRandomAccessNoCoerce for ArrayWindows<'_, T, N> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`rchunks`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.rchunks(2);
/// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
/// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
/// assert_eq!(iter.next(), Some(&['l'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rchunks`]: slice::rchunks
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunks<'a, T: 'a> {
    v: &'a [T],
    chunk_size: usize,
}

/*@

// As for Chunks: without this it would be `false`.
pred<'a, T> <RChunks<'a, T>>.own(t, c) = [_](<[T]>.share)('a, t, c.v);

lem RChunks_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& RChunks_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& RChunks_own::<'a1, T1>(t, RChunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open RChunks_own::<'a0, T0>(t, v);
    slice_share_subtype::<T0, T1>('a1, v.v);
    close RChunks_own::<'a1, T1>(t, RChunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem RChunks_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(RChunks<'a, T>)) == true &*& RChunks_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& RChunks_own::<'a, T>(t1, v);
{
    open RChunks_own::<'a, T>(t0, v);
    is_Send_slice_ref::<'a, T>();
    slice_share_sync::<T>(t1, v.v);
    close RChunks_own::<'a, T>(t1, v);
}

@*/

impl<'a, T: 'a> RChunks<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> Clone for RChunks<'_, T> {
    fn clone(&self) -> Self {
        RChunks { v: self.v, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunks<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <RChunks<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <RChunks<'a, T>>.own(t, c1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open RChunks_own::<'a, T>(t, c);
        if self.v.is_empty() {
            //@ close RChunks_own::<'a, T>(t, c);
            //@ close_slice_option_own::<'a, T>(t, std::option::Option::None);
            None
        } else {
            let n = self.v.len();
            //@ produce_limits(n);
            let s = self.chunk_size;
            //@ produce_limits(s);
            let idx = n.saturating_sub(s);
            // SAFETY: self.chunk_size() > 0, so 0 <= idx < self.v.len().
            // Thus `idx` is in-bounds for `self.v` and can be used as a valid argument for `split_at_mut_unchecked`.
            let (rest, chunk) = unsafe { self.v.split_at_unchecked(idx) };
            self.v = rest;
            //@ assert *self |-> ?c1;
            //@ close RChunks_own::<'a, T>(t, c1);
            //@ close_slice_option_own::<'a, T>(t, std::option::Option::Some(chunk));
            Some(chunk)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            let end = self.v.len() - end;
            let rest = &self.v[..end];
            let (rest, chunk) = rest.split_at(end.saturating_sub(self.chunk_size));
            self.v = rest;
            Some(chunk)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let rem = self.v.len() % self.chunk_size;
            let end = if rem == 0 { self.chunk_size } else { rem };
            Some(&self.v[0..end])
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`: the number of chunks is v.len() / chunk_size, rounded up. Chunk `idx` ends at v.len() - idx * chunk_size.
    //@ req *self |-> ?c &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, ?t, c.v) &*& 0 <= idx &*& 0 < c.chunk_size &*& idx * c.chunk_size < c.v.len();
    //@ ens *self |-> c &*& [q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, result) &*& result.len() == chunk_len(c.v.len() - idx * c.chunk_size, c.chunk_size) &*& ref_origin(result as *T) == ref_origin(c.v as *T + (c.v.len() - idx * c.chunk_size - result.len()));
    //@ on_unwind_ens false;
    {
        //@ open [_]slice_share::<T>()('a, t, c.v);
        //@ mul_mono_l(0, idx, c.chunk_size);
        let n = self.v.len();
        //@ produce_limits(n);
        let end = n - idx * self.chunk_size;
        let start = end.saturating_sub(self.chunk_size);
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        let p = self.v.as_ptr();
        //@ produce_limits(p);
        //@ subslice_valid::<T>(p, c.v.len(), start, end - start);
        //@ subslice_share::<T>(p, start, end - start);
        //@ produce_type_interp::<T>();
        //@ new_slice_begin::<T>('a, t, p + start, end - start);
        let r = unsafe { from_raw_parts(p.add(start), end - start) };
        //@ new_slice_end::<T>('a, t, r);
        //@ leak type_interp::<T>();
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunks<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <RChunks<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <RChunks<'a, T>>.own(t, c1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    // Panics only on `n % s` with chunk_size 0, and then leaves the iterator as it was.
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> c &*& <RChunks<'a, T>>.own(t, c) &*& c.v.len() != 0 &*& c.chunk_size == 0;
    {
        if self.v.is_empty() {
            //@ close_slice_option_own::<'a, T>(t, std::option::Option::None);
            None
        } else {
            let n = self.v.len();
            //@ produce_limits(n);
            let s = self.chunk_size;
            //@ produce_limits(s);
            let remainder = n % s;
            //@ open RChunks_own::<'a, T>(t, c);
            //@ last_chunk_fits(n, s);
            let chunksz = if remainder != 0 { remainder } else { self.chunk_size };
            // SAFETY: similar to Chunks::next_back
            let (fst, snd) = unsafe { self.v.split_at_unchecked(chunksz) };
            self.v = snd;
            //@ assert *self |-> ?c1;
            //@ close RChunks_own::<'a, T>(t, c1);
            //@ close_slice_option_own::<'a, T>(t, std::option::Option::Some(fst));
            Some(fst)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let offset_from_end = (len - 1 - n) * self.chunk_size;
            let end = self.v.len() - offset_from_end;
            let start = end.saturating_sub(self.chunk_size);
            let nth_back = &self.v[start..end];
            self.v = &self.v[end..];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunks<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunks<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunks<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunks<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunks<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`rchunks_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.rchunks_mut(2);
/// ```
///
/// [`rchunks_mut`]: slice::rchunks_mut
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

/*@

// Without this it would be `false`, as for Chunks.
pred<'a, T> <RChunksMut<'a, T>>.own(t, c) = mut_rest::<'a, T>(t, c.v as *T, c.v.len()) &*& 0 < c.chunk_size; // `rchunks_mut` asserts it; `size_hint` divides by it

pred<'a, T> <RChunksMut<'a, T>>.exact_len(c, n) = 0 < c.chunk_size &*& n == chunks_up(c.v.len(), c.chunk_size);
pred<'a, T> <RChunksMut<'a, T>>.len_limits(c) = 0 <= c.v.len() &*& c.v.len() <= usize::MAX;

lem RChunksMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& RChunksMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& RChunksMut_own::<'a1, T>(t, RChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
{
    open RChunksMut_own::<'a0, T>(t, v);
    mut_rest_mono::<'a0, 'a1, T>(v.v as *T);
    upcast_usize(v.chunk_size);
    close RChunksMut_own::<'a1, T>(t, RChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
}

lem RChunksMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& RChunksMut_own::<'a, T>(?t0, ?v) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& RChunksMut_own::<'a, T>(t1, v);
{
    open RChunksMut_own::<'a, T>(t0, v);
    mut_rest_send::<'a, T>(t1, v.v as *T);
    close RChunksMut_own::<'a, T>(t1, v);
}

@*/

impl<'a, T: 'a> RChunksMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size, _marker: PhantomData }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <RChunksMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <RChunksMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open RChunksMut_own::<'a, T>(t, c);
        if self.v.is_empty() {
            //@ close RChunksMut_own::<'a, T>(t, c);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            let n = self.v.len();
            //@ produce_limits(n);
            let s = self.chunk_size;
            //@ produce_limits(s);
            let idx = n.saturating_sub(s);
            //@ mut_rest_take_back::<'a, T>(c.v as *T, idx);
            // SAFETY: self.chunk_size() > 0, so 0 <= idx < self.v.len().
            // Thus `idx` is in-bounds for `self.v` and can be used as a valid argument for `split_at_mut_unchecked`.
            let (rest, chunk) = unsafe { self.v.split_at_mut_unchecked(idx) };
            self.v = rest;
            //@ assert *self |-> ?c1;
            //@ close RChunksMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, chunk as *T, n - idx);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *chunk };
            //@ lend_part_end::<'a, T>(t, chunk as *T, n - idx, r);
            Some(r)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <RChunksMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <RChunksMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // As for `ChunksMut::nth`: both calls of `split_at_mut` have mid <= len, so nothing here panics.
    //@ on_unwind_ens false;
    {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            //@ produce_limits(end);
            let l = self.v.len();
            //@ produce_limits(l);
            //@ let cut = l - end; // the second `end`: in annotations `end` is the first one
            let end = l - end;
            //@ open RChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, cut);
            //@ close RChunksMut_own::<'a, T>(t, c);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (rest, _) = unsafe { self.v.split_at_mut(end) };
            let s = self.chunk_size;
            //@ produce_limits(s);
            let idx = end.saturating_sub(s);
            //@ produce_limits(idx);
            //@ open RChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, idx);
            //@ close RChunksMut_own::<'a, T>(t, c);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (rest, chunk) = unsafe { rest.split_at_mut(idx) };
            //@ open RChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_take_back::<'a, T>(c.v as *T, cut);
            //@ leak mut_part::<'a, T>(t, c.v as *T + cut, l - cut);
            //@ mut_rest_take_back::<'a, T>(c.v as *T, idx);
            self.v = rest;
            //@ assert *self |-> ?c1;
            //@ close RChunksMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, chunk as *T, cut - idx);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *chunk };
            //@ lend_part_end::<'a, T>(t, chunk as *T, cut - idx, r);
            Some(r)
        } else {
            //@ open RChunksMut_own::<'a, T>(t, c);
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ assert *self |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close RChunksMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <RChunksMut<'a, T>>.own(t, self);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <std::option::Option<&'a mut [T]>>.own(t, result) &*& (self.v.len() == 0 || self.chunk_size != 0);
    // Never panics: `n % s` divides by chunk_size, which `own` says is not 0.
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let r = call();
    }
    @*/
    {
        if self.v.is_empty() {
            //@ open RChunksMut_own::<'a, T>(t, self);
            //@ leak mut_rest::<'a, T>(t, self.v as *T, self.v.len());
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            let n = self.v.len();
            //@ produce_limits(n);
            let s = self.chunk_size;
            //@ produce_limits(s);
            //@ open RChunksMut_own::<'a, T>(t, self); // for 0 < chunk_size
            let rem = n % s;
            //@ last_chunk_fits(n, s);
            let end = if rem == 0 { self.chunk_size } else { rem };
            //@ let p = self.v as *T;
            //@ open mut_rest::<'a, T>(t, p, n);
            //@ open mut_part::<'a, T>(t, p, n);
            //@ open iter_elems::<'a, T>(true, t, p, n);
            // `get_unchecked_mut` wants to see the elements, so the borrow is open during the call.
            //@ open_full_borrow(q, 'a, slice_elems_fbc::<T>(t, p, n));
            //@ open slice_elems_fbc::<T>(t, p, n)();
            let last = unsafe { self.v.get_unchecked_mut(0..end) };
            //@ close slice_elems_fbc::<T>(t, p, n)();
            //@ close_full_borrow(slice_elems_fbc::<T>(t, p, n));
            //@ close iter_elems::<'a, T>(true, t, p, n);
            //@ close mut_part::<'a, T>(t, p, n);
            //@ mut_part_split::<'a, T>(p, end);
            //@ leak mut_part::<'a, T>(t, p + end, n - end);
            //@ lend_part_begin::<'a, T>(t, last as *T, end);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *last };
            //@ lend_part_end::<'a, T>(t, last as *T, end, r);
            Some(r)
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`, as for `RChunks`: chunk `idx` ends at v.len() - idx * chunk_size. The caller also hands over the borrow of the elements of this
    // chunk, so it cannot ask for the same chunk twice.
    /*@
    req thread_token(?t) &*& *self |-> ?c &*& slice_ptr_valid::<T>(c.v as *T, c.v.len()) == true &*& 0 <= idx &*& 0 < c.chunk_size &*& idx * c.chunk_size < c.v.len() &*&
        [?q]lifetime_token('a) &*& full_borrow('a, slice_elems_fbc::<T>(t,
            c.v as *T + (c.v.len() - idx * c.chunk_size - chunk_len(c.v.len() - idx * c.chunk_size, c.chunk_size)),
            chunk_len(c.v.len() - idx * c.chunk_size, c.chunk_size)));
    @*/
    /*@
    ens thread_token(t) &*& *self |-> c &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        result.len() == chunk_len(c.v.len() - idx * c.chunk_size, c.chunk_size) &*&
        (result as *T as pointer).address == ((c.v as *T + (c.v.len() - idx * c.chunk_size - result.len())) as pointer).address;
    @*/
    //@ on_unwind_ens false;
    {
        //@ mul_mono_l(0, idx, c.chunk_size);
        let n = self.v.len();
        //@ produce_limits(n);
        let end = n - idx * self.chunk_size;
        let start = end.saturating_sub(self.chunk_size);
        // SAFETY: see comments for `RChunks::__iterator_get_unchecked` and
        // `ChunksMut::__iterator_get_unchecked`, `self.v`.
        let p = self.v.as_mut_ptr();
        //@ produce_limits(p);
        //@ subslice_valid::<T>(p, c.v.len(), start, end - start);
        //@ lend_slice_begin::<'a, T>(t, p + start, end - start);
        let r = unsafe { from_raw_parts_mut(p.add(start), end - start) };
        //@ lend_new_slice_end::<'a, T>(t, p + start, end - start, r as *[T]);
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    // As for ChunksMut: asks only for the last chunk, which is at the beginning here, and 0 < chunk_size.
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& 0 < c.chunk_size &*&
        if c.v.len() == 0 { true } else { mut_begin::<'a, T>(t, c.v as *T, c.v.len(), last_len(c.v.len(), c.chunk_size)) };
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <std::option::Option<&'a mut [T]>>.own(t, result) &*&
        match result {
            Option::None => c.v.len() == 0 &*& c1 == c,
            Option::Some(r) =>
                0 < c.v.len() &*& 0 < c.chunk_size &*& c1.chunk_size == c.chunk_size &*& c1.v as *T == c.v as *T + r.len() &*&
                0 <= c1.v.len() &*& c1.v.len() == c.v.len() - last_len(c.v.len(), c.chunk_size) &*&
                r.len() == last_len(c.v.len(), c.chunk_size) &*& (r as *T as pointer).address == (c.v as *T as pointer).address
        };
    @*/
    // Never panics: `n % s` divides by chunk_size, which is not 0.
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert *self |-> ?c;
        open RChunksMut_own::<'a, T>(_t, c);
        mut_rest_len::<'a, T>(c.v as *T);
        if c.v.len() != 0 {
            last_chunk_fits(c.v.len(), c.chunk_size);
            mut_rest_to_begin::<'a, T>(c.v as *T, last_len(c.v.len(), c.chunk_size));
        }
        let r = call();
        assert *self |-> ?c1;
        close RChunksMut_own::<'a, T>(_t, c1);
    }
    @*/
    {
        if self.v.is_empty() {
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            let n = self.v.len();
            //@ produce_limits(n);
            let s = self.chunk_size;
            //@ produce_limits(s);
            let remainder = n % s;
            //@ last_chunk_fits(n, s);
            let sz = if remainder != 0 { remainder } else { self.chunk_size };
            //@ open mut_begin::<'a, T>(t, c.v as *T, n, sz);
            //@ subslice_valid::<T>(c.v as *T, n, sz, n - sz);
            // SAFETY: Similar to `Chunks::next_back`
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(sz) };
            self.v = tail;
            //@ lend_part_begin::<'a, T>(t, head as *T, sz);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *head };
            //@ lend_part_end::<'a, T>(t, head as *T, sz, r);
            Some(r)
        }
    }

    #[inline]
    fn nth_back<'b>(&'b mut self, n: usize) -> Option<Self::Item>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& *self |-> ?c &*& <RChunksMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [qb]lifetime_token('b) &*& *self |-> ?c1 &*& <RChunksMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // As for ChunksMut, nothing here panics.
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open_full_borrow(_q_b/2, 'b, RChunksMut_full_borrow_content::<'a, T>(_t, self));
        open RChunksMut_full_borrow_content::<'a, T>(_t, self)();
        let result = call();
        close RChunksMut_full_borrow_content::<'a, T>(_t, self)();
        close_full_borrow(RChunksMut_full_borrow_content::<'a, T>(_t, self));
        leak full_borrow('b, RChunksMut_full_borrow_content::<'a, T>(_t, self));
    }
    @*/
    {
        // As for ChunksMut.
        //@ open RChunksMut_own::<'a, T>(t, c); // for 0 < chunk_size
        //@ close RChunksMut_own::<'a, T>(t, c);
        //@ close token_aside('a, q);
        //@ close <RChunksMut<'a, T>>.exact_len(c, chunks_up(c.v.len(), c.chunk_size));
        //@ let me = self;
        let len = self.len();
        //@ open <RChunksMut<'a, T>>.len_limits(c);
        //@ produce_limits(len);
        //@ produce_limits(n);
        if n < len {
            //@ let l = c.v.len();
            let k = len - 1 - n;
            let s = self.chunk_size;
            //@ produce_limits(s);
            //@ chunks_up_index(l, s, k);
            // can't underflow because `n < len`
            let offset_from_end = k * s;
            let end = self.v.len() - offset_from_end;
            let start = end.saturating_sub(self.chunk_size);
            //@ open RChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, end);
            //@ mut_rest_facts::<'a, T>(c.v as *T, start);
            //@ close RChunksMut_own::<'a, T>(t, c);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            //@ open token_aside('a, q);
            //@ open RChunksMut_own::<'a, T>(t, c);
            //@ mut_rest_take::<'a, T>(c.v as *T, end);
            //@ mut_part_split::<'a, T>(c.v as *T, start);
            //@ leak mut_part::<'a, T>(t, c.v as *T, start);
            self.v = tail;
            //@ assert *me |-> ?c1;
            //@ close RChunksMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, nth_back as *T, end - start);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ lend_part_end::<'a, T>(t, nth_back as *T, end - start, r);
            Some(r)
        } else {
            //@ open token_aside('a, q);
            //@ open RChunksMut_own::<'a, T>(t, c);
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ assert *me |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close RChunksMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunksMut<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksMut<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Send for RChunksMut<'_, T> where T: Send {}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Sync for RChunksMut<'_, T> where T: Sync {}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last
/// up to `chunk_size-1` elements will be omitted but can be retrieved from
/// the [`remainder`] function from the iterator.
///
/// This struct is created by the [`rchunks_exact`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.rchunks_exact(2);
/// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
/// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rchunks_exact`]: slice::rchunks_exact
/// [`remainder`]: RChunksExact::remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksExact<'a, T: 'a> {
    v: &'a [T],
    rem: &'a [T],
    chunk_size: usize,
}

/*@

// As for Chunks: without this it would be `false`.
pred<'a, T> <RChunksExact<'a, T>>.own(t, c) = [_](<[T]>.share)('a, t, c.v) &*& [_](<[T]>.share)('a, t, c.rem);

lem RChunksExact_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& RChunksExact_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& RChunksExact_own::<'a1, T1>(t, RChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open RChunksExact_own::<'a0, T0>(t, v);
    slice_share_subtype::<T0, T1>('a1, v.v);
    slice_share_subtype::<T0, T1>('a1, v.rem);
    close RChunksExact_own::<'a1, T1>(t, RChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem RChunksExact_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(RChunksExact<'a, T>)) == true &*& RChunksExact_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& RChunksExact_own::<'a, T>(t1, v);
{
    open RChunksExact_own::<'a, T>(t0, v);
    is_Send_slice_ref::<'a, T>();
    slice_share_sync::<T>(t1, v.v);
    slice_share_sync::<T>(t1, v.rem);
    close RChunksExact_own::<'a, T>(t1, v);
}

@*/

impl<'a, T> RChunksExact<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, slice);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <RChunksExact<'a, T>>.own(t, result);
    // Panics only on `n % chunk_size` with chunk_size 0.
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& chunk_size == 0;
    {
        let n = slice.len();
        //@ produce_limits(n);
        let rem = n % chunk_size;
        //@ div_rem_nonneg(n, chunk_size);
        //@ if n < chunk_size { div_rem_nonneg_unique(n, chunk_size, 0, n); }
        // SAFETY: 0 <= rem <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_unchecked(rem) };
        let r = Self { v: snd, rem: fst, chunk_size };
        //@ close RChunksExact_own::<'a, T>(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    ///
    /// # Example
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.rchunks_exact(2);
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), None);
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// ```
    #[must_use]
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    pub const fn remainder(&self) -> &'a [T] {
        self.rem
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Clone for RChunksExact<'a, T> {
    fn clone(&self) -> RChunksExact<'a, T> {
        RChunksExact { v: self.v, rem: self.rem, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksExact<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.v.len() - self.chunk_size);
            self.v = fst;
            Some(snd)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            self.v = &self.v[..self.v.len() - end];
            self.next()
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`: the number of chunks is v.len() / chunk_size. Chunk `idx` ends at v.len() - idx * chunk_size.
    //@ req *self |-> ?c &*& [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, ?t, c.v) &*& 0 <= idx &*& 0 < c.chunk_size &*& idx * c.chunk_size + c.chunk_size <= c.v.len();
    //@ ens *self |-> c &*& [q]lifetime_token('a) &*& [_](<[T]>.share)('a, t, result) &*& ref_origin(result as *T) == ref_origin(c.v as *T + (c.v.len() - idx * c.chunk_size - c.chunk_size)) &*& result.len() == c.chunk_size;
    //@ on_unwind_ens false;
    {
        //@ open [_]slice_share::<T>()('a, t, c.v);
        //@ mul_mono_l(0, idx, c.chunk_size);
        let n = self.v.len();
        //@ produce_limits(n);
        let end = n - idx * self.chunk_size;
        let start = end - self.chunk_size;
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        let p = self.v.as_ptr();
        //@ produce_limits(p);
        //@ subslice_valid::<T>(p, c.v.len(), start, c.chunk_size);
        //@ subslice_share::<T>(p, start, c.chunk_size);
        //@ produce_type_interp::<T>();
        //@ new_slice_begin::<T>('a, t, p + start, c.chunk_size);
        let r = unsafe { from_raw_parts(p.add(start), self.chunk_size) };
        //@ new_slice_end::<T>('a, t, r);
        //@ leak type_interp::<T>();
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksExact<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.chunk_size);
            self.v = snd;
            Some(fst)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            // now that we know that `n` corresponds to a chunk,
            // none of these operations can underflow/overflow
            let offset = (len - n) * self.chunk_size;
            let start = self.v.len() - offset;
            let end = start + self.chunk_size;
            let nth_back = &self.v[start..end];
            self.v = &self.v[end..];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> ExactSizeIterator for RChunksExact<'a, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksExact<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksExact<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksExact<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksExact<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last up to
/// `chunk_size-1` elements will be omitted but can be retrieved from the
/// [`into_remainder`] function from the iterator.
///
/// This struct is created by the [`rchunks_exact_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.rchunks_exact_mut(2);
/// ```
///
/// [`rchunks_exact_mut`]: slice::rchunks_exact_mut
/// [`into_remainder`]: RChunksExactMut::into_remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksExactMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    rem: &'a mut [T],
    chunk_size: usize,
}

/*@

// Without this it would be `false`, as for Chunks.
pred<'a, T> <RChunksExactMut<'a, T>>.own(t, c) =
    mut_rest::<'a, T>(t, c.v as *T, c.v.len()) &*& mut_part::<'a, T>(t, c.rem as *T, c.rem.len()) &*& 0 < c.chunk_size; // `new` divides by it

pred<'a, T> <RChunksExactMut<'a, T>>.exact_len(c, n) = 0 < c.chunk_size &*& n == chunks_down(c.v.len(), c.chunk_size);
pred<'a, T> <RChunksExactMut<'a, T>>.len_limits(c) = 0 <= c.v.len() &*& c.v.len() <= usize::MAX;

lem RChunksExactMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& RChunksExactMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& RChunksExactMut_own::<'a1, T>(t, RChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
{
    open RChunksExactMut_own::<'a0, T>(t, v);
    mut_rest_mono::<'a0, 'a1, T>(v.v as *T);
    mut_part_mono::<'a0, 'a1, T>(v.rem as *T);
    upcast_usize(v.chunk_size);
    close RChunksExactMut_own::<'a1, T>(t, RChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
}

lem RChunksExactMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& RChunksExactMut_own::<'a, T>(?t0, ?v) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& RChunksExactMut_own::<'a, T>(t1, v);
{
    open RChunksExactMut_own::<'a, T>(t0, v);
    mut_rest_send::<'a, T>(t1, v.v as *T);
    mut_part_send::<'a, T>(t1, v.rem as *T);
    close RChunksExactMut_own::<'a, T>(t1, v);
}

@*/

impl<'a, T> RChunksExactMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice));
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <RChunksExactMut<'a, T>>.own(t, result) &*& chunk_size != 0;
    // Panics only on `n % chunk_size` with chunk_size 0, and then the borrow of the slice is as it was.
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice)) &*& chunk_size == 0;
    /*@
    safety_proof {
        let r = call();
        // Only after a panic: then nothing is left to use the borrow.
        if chunk_size == 0 { leak full_borrow('a, <[T]>.full_borrow_content(_t, slice)); }
    }
    @*/
    {
        // As in `IterMut::new`, the borrow is open during the call of `len`.
        //@ open_full_borrow(q, 'a, <[T]>.full_borrow_content(t, slice));
        //@ open slice_full_borrow_content::<T>(t, slice)();
        let n = slice.len();
        //@ close slice_full_borrow_content::<T>(t, slice)();
        //@ close_full_borrow(<[T]>.full_borrow_content(t, slice));
        //@ produce_limits(n);
        let rem = n % chunk_size;
        //@ div_rem_nonneg(n, chunk_size);
        //@ if n < chunk_size { div_rem_nonneg_unique(n, chunk_size, 0, n); }
        // SAFETY: 0 <= rem <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(rem) };
        //@ slice_borrow_to_mut_part::<'a, T>(t, fst);
        //@ slice_borrow_to_mut_part::<'a, T>(t, snd);
        //@ mut_rest_close::<'a, T>(snd as *T);
        //@ produce_limits(chunk_size);
        let r = Self { v: snd, rem: fst, chunk_size };
        //@ close RChunksExactMut_own::<'a, T>(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    pub const fn into_remainder(self) -> &'a mut [T] {
        self.rem
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksExactMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <RChunksExactMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <RChunksExactMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // Nothing here panics: `<*mut [T]>::split_at_mut` panics only if mid > len (see ../../TRUSTED-BASE.md), and here mid <= len.
    //@ on_unwind_ens false;
    {
        let n = self.v.len();
        //@ produce_limits(n);
        let s = self.chunk_size;
        //@ produce_limits(s);
        if n < s {
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            let len = self.v.len();
            //@ open RChunksExactMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, n - s);
            //@ close RChunksExactMut_own::<'a, T>(t, c);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(len - self.chunk_size) };
            //@ open RChunksExactMut_own::<'a, T>(t, c);
            //@ mut_rest_take_back::<'a, T>(c.v as *T, n - s);
            self.v = head;
            //@ assert *self |-> ?c1;
            //@ close RChunksExactMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, tail as *T, s);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *tail };
            //@ lend_part_end::<'a, T>(t, tail as *T, s, r);
            Some(r)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*& <RChunksExactMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <RChunksExactMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open RChunksExactMut_own::<'a, T>(t, c);
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            //@ produce_limits(end);
            let l = self.v.len();
            //@ produce_limits(l);
            let idx = l - end;
            //@ mut_rest_take_back::<'a, T>(c.v as *T, idx);
            //@ leak mut_part::<'a, T>(t, c.v as *T + idx, l - idx);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (fst, _) = unsafe { self.v.split_at_mut(idx) };
            self.v = fst;
            //@ assert *self |-> ?c1;
            //@ close RChunksExactMut_own::<'a, T>(t, c1);
            let r = self.next();
            //@ end_ref_mut_::<RChunksExactMut<'a, T>>();
            r
        } else {
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ assert *self |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close RChunksExactMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
    // `idx < self.len()`, as for `RChunksExact`: chunk `idx` ends at v.len() - idx * chunk_size. The caller also hands over the borrow of the elements of
    // this chunk, so it cannot ask for the same chunk twice.
    /*@
    req thread_token(?t) &*& *self |-> ?c &*& slice_ptr_valid::<T>(c.v as *T, c.v.len()) == true &*& 0 <= idx &*& 0 < c.chunk_size &*&
        idx * c.chunk_size + c.chunk_size <= c.v.len() &*&
        [?q]lifetime_token('a) &*& full_borrow('a, slice_elems_fbc::<T>(t, c.v as *T + (c.v.len() - idx * c.chunk_size - c.chunk_size), c.chunk_size));
    @*/
    /*@
    ens thread_token(t) &*& *self |-> c &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        (result as *T as pointer).address == ((c.v as *T + (c.v.len() - idx * c.chunk_size - c.chunk_size)) as pointer).address &*& result.len() == c.chunk_size;
    @*/
    //@ on_unwind_ens false;
    {
        //@ mul_mono_l(0, idx, c.chunk_size);
        let n = self.v.len();
        //@ produce_limits(n);
        let end = n - idx * self.chunk_size;
        let start = end - self.chunk_size;
        // SAFETY: see comments for `RChunksMut::__iterator_get_unchecked` and `self.v`.
        let p = self.v.as_mut_ptr();
        //@ produce_limits(p);
        //@ subslice_valid::<T>(p, c.v.len(), start, c.chunk_size);
        //@ lend_slice_begin::<'a, T>(t, p + start, c.chunk_size);
        let r = unsafe { from_raw_parts_mut(p.add(start), self.chunk_size) };
        //@ lend_new_slice_end::<'a, T>(t, p + start, c.chunk_size, r as *[T]);
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksExactMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    // As for ChunksMut: asks only for the last chunk, which is at the beginning here.
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?c &*&
        if c.v.len() < c.chunk_size { true } else { mut_begin::<'a, T>(t, c.v as *T, c.v.len(), c.chunk_size) };
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?c1 &*& <std::option::Option<&'a mut [T]>>.own(t, result) &*&
        match result {
            Option::None => c.v.len() < c.chunk_size &*& c1 == c,
            Option::Some(r) =>
                c.chunk_size <= c.v.len() &*& c1.chunk_size == c.chunk_size &*& c1.rem == c.rem &*& c1.v as *T == c.v as *T + c.chunk_size &*& c1.v.len() == c.v.len() - c.chunk_size &*&
                r.len() == c.chunk_size &*& (r as *T as pointer).address == (c.v as *T as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert *self |-> ?c;
        open RChunksExactMut_own::<'a, T>(_t, c);
        if c.chunk_size <= c.v.len() { mut_rest_to_begin::<'a, T>(c.v as *T, c.chunk_size); }
        let r = call();
        assert *self |-> ?c1;
        close RChunksExactMut_own::<'a, T>(_t, c1);
    }
    @*/
    {
        let n = self.v.len();
        //@ produce_limits(n);
        let s = self.chunk_size;
        //@ produce_limits(s);
        if n < s {
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        } else {
            //@ open mut_begin::<'a, T>(t, c.v as *T, n, s);
            //@ subslice_valid::<T>(c.v as *T, n, s, n - s);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(self.chunk_size) };
            self.v = tail;
            //@ lend_part_begin::<'a, T>(t, head as *T, s);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *head };
            //@ lend_part_end::<'a, T>(t, head as *T, s, r);
            Some(r)
        }
    }

    #[inline]
    fn nth_back<'b>(&'b mut self, n: usize) -> Option<Self::Item>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& *self |-> ?c &*& <RChunksExactMut<'a, T>>.own(t, c);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [qb]lifetime_token('b) &*& *self |-> ?c1 &*& <RChunksExactMut<'a, T>>.own(t, c1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    // As for ChunksMut, nothing here panics.
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open_full_borrow(_q_b/2, 'b, RChunksExactMut_full_borrow_content::<'a, T>(_t, self));
        open RChunksExactMut_full_borrow_content::<'a, T>(_t, self)();
        let result = call();
        close RChunksExactMut_full_borrow_content::<'a, T>(_t, self)();
        close_full_borrow(RChunksExactMut_full_borrow_content::<'a, T>(_t, self));
        leak full_borrow('b, RChunksExactMut_full_borrow_content::<'a, T>(_t, self));
    }
    @*/
    {
        // As for ChunksMut: the iterator's `own` stays closed, and the token of 'a aside, until the `split_at_mut` calls are done.
        //@ open RChunksExactMut_own::<'a, T>(t, c); // for 0 < chunk_size
        //@ close RChunksExactMut_own::<'a, T>(t, c);
        //@ close token_aside('a, q);
        //@ close <RChunksExactMut<'a, T>>.exact_len(c, chunks_down(c.v.len(), c.chunk_size));
        //@ let me = self;
        let len = self.len();
        //@ open <RChunksExactMut<'a, T>>.len_limits(c);
        //@ produce_limits(len);
        //@ produce_limits(n);
        if n < len {
            //@ let l = c.v.len();
            // now that we know that `n` corresponds to a chunk,
            // none of these operations can underflow/overflow
            let k = len - n;
            let s = self.chunk_size;
            //@ produce_limits(s);
            //@ chunks_down_count(l, s, k);
            let offset = k * s;
            let start = self.v.len() - offset;
            let end = start + self.chunk_size;
            //@ open RChunksExactMut_own::<'a, T>(t, c);
            //@ mut_rest_facts::<'a, T>(c.v as *T, end);
            //@ mut_rest_facts::<'a, T>(c.v as *T, start);
            //@ close RChunksExactMut_own::<'a, T>(t, c);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            //@ open token_aside('a, q);
            //@ open RChunksExactMut_own::<'a, T>(t, c);
            //@ mut_rest_take::<'a, T>(c.v as *T, end);
            //@ mut_part_split::<'a, T>(c.v as *T, start);
            //@ leak mut_part::<'a, T>(t, c.v as *T, start);
            self.v = tail;
            //@ assert *me |-> ?c1;
            //@ close RChunksExactMut_own::<'a, T>(t, c1);
            //@ lend_part_begin::<'a, T>(t, nth_back as *T, s);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ lend_part_end::<'a, T>(t, nth_back as *T, s, r);
            Some(r)
        } else {
            //@ open token_aside('a, q);
            //@ open RChunksExactMut_own::<'a, T>(t, c);
            //@ leak mut_rest::<'a, T>(t, c.v as *T, c.v.len());
            self.v = &mut [];
            //@ assert *me |-> ?c1;
            //@ close mut_rest::<'a, T>(t, c1.v as *T, c1.v.len());
            //@ close RChunksExactMut_own::<'a, T>(t, c1);
            //@ close std::option::Option_own::<&'a mut [T]>(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunksExactMut<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksExactMut<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksExactMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksExactMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksExactMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Send for RChunksExactMut<'_, T> where T: Send {}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Sync for RChunksExactMut<'_, T> where T: Sync {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Iter<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Iter<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for IterMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for IterMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over slice in (non-overlapping) chunks separated by a predicate.
///
/// This struct is created by the [`chunk_by`] method on [slices].
///
/// [`chunk_by`]: slice::chunk_by
/// [slices]: slice
#[stable(feature = "slice_group_by", since = "1.77.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunkBy<'a, T: 'a, P> {
    slice: &'a [T],
    predicate: P,
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> ChunkBy<'a, T, P> {
    pub(super) const fn new(slice: &'a [T], predicate: P) -> Self {
        ChunkBy { slice, predicate }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> Iterator for ChunkBy<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let (head, tail) = self.slice.split_at(len);
            self.slice = tail;
            Some(head)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.slice.is_empty() { (0, Some(0)) } else { (1, Some(self.slice.len())) }
    }

    #[inline]
    fn count(mut self) -> usize {
        let Some((mut previous, rest)) = self.slice.split_first() else {
            return 0;
        };

        let mut count = 1;
        for current in rest {
            count += usize::from(!(self.predicate)(previous, current));
            previous = current;
        }
        count
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> DoubleEndedIterator for ChunkBy<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next_back() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let (head, tail) = self.slice.split_at(self.slice.len() - len);
            self.slice = head;
            Some(tail)
        }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> FusedIterator for ChunkBy<'a, T, P> where P: FnMut(&T, &T) -> bool {}

#[stable(feature = "slice_group_by_clone", since = "1.89.0")]
impl<'a, T: 'a, P: Clone> Clone for ChunkBy<'a, T, P> {
    fn clone(&self) -> Self {
        Self { slice: self.slice, predicate: self.predicate.clone() }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a + fmt::Debug, P> fmt::Debug for ChunkBy<'a, T, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChunkBy").field("slice", &self.slice).finish()
    }
}

/// An iterator over slice in (non-overlapping) mutable chunks separated
/// by a predicate.
///
/// This struct is created by the [`chunk_by_mut`] method on [slices].
///
/// [`chunk_by_mut`]: slice::chunk_by_mut
/// [slices]: slice
#[stable(feature = "slice_group_by", since = "1.77.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunkByMut<'a, T: 'a, P> {
    slice: &'a mut [T],
    predicate: P,
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> ChunkByMut<'a, T, P> {
    pub(super) const fn new(slice: &'a mut [T], predicate: P) -> Self {
        ChunkByMut { slice, predicate }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> Iterator for ChunkByMut<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let slice = mem::take(&mut self.slice);
            let (head, tail) = slice.split_at_mut(len);
            self.slice = tail;
            Some(head)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.slice.is_empty() { (0, Some(0)) } else { (1, Some(self.slice.len())) }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> DoubleEndedIterator for ChunkByMut<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next_back() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let slice = mem::take(&mut self.slice);
            let (head, tail) = slice.split_at_mut(slice.len() - len);
            self.slice = head;
            Some(tail)
        }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> FusedIterator for ChunkByMut<'a, T, P> where P: FnMut(&T, &T) -> bool {}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a + fmt::Debug, P> fmt::Debug for ChunkByMut<'a, T, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChunkByMut").field("slice", &self.slice).finish()
    }
}

/// Verify the safety of the code implemented in this module (including generated code from macros).
#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::kani;

    fn any_slice<T>(orig_slice: &[T]) -> &[T] {
        if kani::any() {
            let last = kani::any_where(|idx: &usize| *idx <= orig_slice.len());
            let first = kani::any_where(|idx: &usize| *idx <= last);
            &orig_slice[first..last]
        } else {
            let ptr = kani::any_where::<usize, _>(|val| *val != 0) as *const T;
            kani::assume(ptr.is_aligned());
            unsafe { crate::slice::from_raw_parts(ptr, 0) }
        }
    }

    fn any_iter<'a, T>(orig_slice: &'a [T]) -> Iter<'a, T> {
        let slice = any_slice(orig_slice);
        Iter::new(slice)
    }

    /// Macro that generates a harness for a given `Iter` method.
    ///
    /// Takes the name of the harness, the element type, and an expression to check.
    macro_rules! check_safe_abstraction {
        ($harness:ident, $elem_ty:ty, $call:expr) => {
            #[kani::proof]
            fn $harness() {
                let array: [$elem_ty; MAX_LEN] = kani::any();
                let mut iter = any_iter::<$elem_ty>(&array);
                let target = $call;
                target(&mut iter);
                kani::assert(iter.is_safe(), "Iter is safe");
            }
        };
    }

    /// Macro that generates a harness for a given unsafe `Iter` method.
    ///
    /// Takes:
    /// 1. The name of the harness
    /// 2. the element type
    /// 3. the target function
    /// 4. the optional arguments.
    macro_rules! check_unsafe_contracts {
        ($harness:ident, $elem_ty:ty, $func:ident($($args:expr),*)) => {
            #[kani::proof_for_contract(Iter::$func)]
            fn $harness() {
                let array: [$elem_ty; MAX_LEN] = kani::any();
                let mut iter = any_iter::<$elem_ty>(&array);
                let _ = unsafe { iter.$func($($args),*) };
            }
        };
    }

    macro_rules! check_iter_with_ty {
        ($module:ident, $ty:ty, $max:expr) => {
            mod $module {
                use super::*;
                const MAX_LEN: usize = $max;

                #[kani::proof]
                fn check_new_iter() {
                    let array: [$ty; MAX_LEN] = kani::any();
                    let slice = any_slice::<$ty>(&array);
                    let mut iter = Iter::new(slice);
                    kani::assert(iter.is_safe(), "Iter is safe");
                }

                /// Count consumes the value, thus, invoke it directly.
                #[kani::proof]
                fn check_count() {
                    let array: [$ty; MAX_LEN] = kani::any();
                    let mut iter = any_iter::<$ty>(&array);
                    iter.count();
                }

                #[kani::proof]
                fn check_default() {
                    let iter: Iter<'_, $ty> = Iter::default();
                    kani::assert(iter.is_safe(), "Iter is safe");
                }

                check_unsafe_contracts!(check_next_back_unchecked, $ty, next_back_unchecked());
                check_unsafe_contracts!(check_post_inc_start, $ty, post_inc_start(kani::any()));
                check_unsafe_contracts!(check_pre_dec_end, $ty, pre_dec_end(kani::any()));

                // Public functions that call safe abstraction `make_slice`.
                check_safe_abstraction!(check_as_slice, $ty, |iter: &mut Iter<'_, $ty>| {
                    iter.as_slice();
                });
                check_safe_abstraction!(check_as_ref, $ty, |iter: &mut Iter<'_, $ty>| {
                    iter.as_ref();
                });

                check_safe_abstraction!(check_advance_back_by, $ty, |iter: &mut Iter<'_, $ty>| {
                    iter.advance_back_by(kani::any());
                });

                check_safe_abstraction!(check_is_empty, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.is_empty();
                });
                check_safe_abstraction!(check_len, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.len();
                });
                check_safe_abstraction!(check_size_hint, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.size_hint();
                });
                check_safe_abstraction!(check_nth, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.nth(kani::any());
                });
                check_safe_abstraction!(check_advance_by, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.advance_by(kani::any());
                });
                check_safe_abstraction!(check_next_back, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.next_back();
                });
                check_safe_abstraction!(check_nth_back, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.nth_back(kani::any());
                });
                check_safe_abstraction!(check_next, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.next();
                });

                // Ensure that clone always generates a safe object.
                check_safe_abstraction!(check_clone, $ty, |iter: &mut Iter<'_, $ty>| {
                    kani::assert(iter.clone().is_safe(), "Clone is safe");
                });
            }
        };
    }

    // FIXME: Add harnesses for ZST with alignment > 1.
    check_iter_with_ty!(verify_unit, (), isize::MAX as usize);
    check_iter_with_ty!(verify_u8, u8, u32::MAX as usize);
    check_iter_with_ty!(verify_char, char, 50);
    check_iter_with_ty!(verify_tup, (char, u8), 50);
}

/*@

// The part of a ChunksExactMut still iterated (`v`) is a whole number of chunks (see its `own`): `new` makes it so, and
// `next_back` and `nth_back` keep it. (Placed last in the file so that the occurrence counts of ../iter.rs-negative stay as they were.)

// `new`: fst_len = len - len % chunk_size lies inside the slice and is a multiple of the chunk size.
fix chunks_exact_split_position(l: i32, c: i32) -> i32 { l - l % c }

lem chunks_exact_split_is_whole_chunks(l: i32, c: i32)
    req 0 <= l &*& 0 < c;
    ens chunks_exact_split_position(l, c) <= l &*& 0 <= chunks_exact_split_position(l, c) &*& chunks_exact_split_position(l, c) % c == 0;
{
    div_rem_nonneg(l, c);
    mul_mono_l(0, l / c, c);
    div_rem_nonneg_unique(l - l % c, c, l / c, 0);
}

// `next_back`: taking the last chunk off whole chunks leaves whole chunks, and the chunk taken is chunk_size long.
lem chunks_exact_next_back_keeps_whole_chunks(v: i32, c: i32)
    req 0 <= v &*& 0 < c &*& v % c == 0 &*& v >= c;
    ens (v - c) % c == 0 &*& v - (v - c) == c;
{
    div_rem_nonneg(v, c);
    div_rem_nonneg_unique(v - c, c, v / c - 1, 0);
}

// `nth_back(b)`: what is left before the chunk taken, (v / c - 1 - b) * c elements, or none if b is past the end, is whole chunks.
fix chunks_exact_rest_len(v: i32, c: i32, b: i32) -> i32 { if b < v / c { (v / c - 1 - b) * c } else { 0 } }

lem chunks_exact_nth_back_rest_is_whole_chunks(v: i32, c: i32, b: i32)
    req 0 <= v &*& 0 < c &*& 0 <= b &*& v % c == 0;
    ens chunks_exact_rest_len(v, c, b) % c == 0;
{
    if b < v / c {
        div_rem_nonneg(v, c);
        mul_mono_l(0, v / c - 1 - b, c);
        div_rem_nonneg_unique((v / c - 1 - b) * c, c, v / c - 1 - b, 0);
    } else {
        div_rem_nonneg_unique(0, c, 0, 0);
    }
}

// `nth(n)`: taking n whole chunks off the front of whole chunks leaves whole chunks.
lem chunks_exact_nth_rest_is_whole_chunks(v: i32, c: i32, n: i32)
    req 0 <= v &*& 0 < c &*& 0 <= n &*& n * c <= v &*& v % c == 0;
    ens (v - n * c) % c == 0;
{
    div_rem_nonneg(v, c);
    div_rem_nonneg_unique(v - n * c, c, v / c - n, 0);
}

@*/
