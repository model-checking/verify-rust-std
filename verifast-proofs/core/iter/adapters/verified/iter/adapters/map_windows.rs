use crate::iter::FusedIterator;
use crate::mem::{ManuallyDrop, MaybeUninit, SizedTypeProperties};
use crate::ub_checks::Invariant;
use crate::{fmt, ptr};

/// An iterator over the mapped windows of another iterator.
///
/// This `struct` is created by the [`Iterator::map_windows`]. See its
/// documentation for more information.
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[unstable(feature = "iter_map_windows", issue = "87155")]
pub struct MapWindows<I: Iterator, F, const N: usize> {
    f: F,
    inner: MapWindowsInner<I, N>,
}

struct MapWindowsInner<I: Iterator, const N: usize> {
    iter: I,
    // Since iterators are assumed lazy, i.e. it only yields an item when
    // `Iterator::next()` is called, and `MapWindows` is not an exception.
    //
    // Before the first iteration, we keep the buffer `None`. When the user
    // first call `next` or other methods that makes the iterator advance,
    // we collect the first `N` items yielded from the inner iterator and
    // put it into the buffer.
    //
    // When the inner iterator has returned a `None`, we take
    // away this `buffer` and leave it `None` to reclaim its resources.
    //
    // FIXME: should we shrink the size of `buffer` using niche optimization?
    buffer: Option<Buffer<I::Item, N>>,
}

/// `Buffer<T, N>` is semantically `[MaybeUninit<T>; 2 * N]`. This helps
/// reduce moves while iterating. However, due
/// to limitations of const generics, we use this different type. Note that
/// it has the same underlying memory layout.
///
/// # Safety invariant
///
/// `self.buffer[self.start..self.start + N]` must be initialized,
/// with all other elements being uninitialized. This also
/// implies that `self.start <= N`.
struct Buffer<T, const N: usize> {
    buffer: [[MaybeUninit<T>; N]; 2],
    start: usize,
}

/*@
fix flat_2xN_list<T, N>(hs: list<[std::mem::MaybeUninit<T>; N]>) -> list<std::mem::MaybeUninit<T>> {
    match hs {
        nil => nil,
        cons(h, rest) => append(
            Array_elems::<std::mem::MaybeUninit<T>, N>(h),
            flat_2xN_list::<T, N>(rest)
        )
    }
}

fix flat_2xN<T, N>(buf: [[std::mem::MaybeUninit<T>; N]; 2]) -> list<std::mem::MaybeUninit<T>> {
    flat_2xN_list::<T, N>(Array_elems::<[std::mem::MaybeUninit<T>; N], 2>(buf))
}

lem flatten_2xN_mu<T, N>(p: *[[std::mem::MaybeUninit<T>; N]; 2])
    req [?f](*p |-> ?buf) &*& 0 <= int_of_const(typeid(N));
    ens [f](p as *std::mem::MaybeUninit<T>)[..2 * int_of_const(typeid(N))] |-> flat_2xN::<T, N>(buf);
{
    std::mem::array_type_size_bound::<std::mem::MaybeUninit<T>, N>();
    std::mem::array_type_size_bound::<[std::mem::MaybeUninit<T>; N], 2>();
    Array_to_array::<[std::mem::MaybeUninit<T>; N], 2>(p);
    let p2 = p as *[std::mem::MaybeUninit<T>; N];
    open [f]array::<[std::mem::MaybeUninit<T>; N]>(p2, 2, ?hs);
    open [f]array::<[std::mem::MaybeUninit<T>; N]>(p2 + 1, 1, ?hs1);
    open [f]array::<[std::mem::MaybeUninit<T>; N]>(p2 + 2, 0, ?hs2);
    Array_to_array::<std::mem::MaybeUninit<T>, N>(p2);
    Array_to_array::<std::mem::MaybeUninit<T>, N>(p2 + 1);
    array_join::<std::mem::MaybeUninit<T>>(p as *std::mem::MaybeUninit<T>);
}

lem unflatten_2xN_mu<T, N>(p: *[[std::mem::MaybeUninit<T>; N]; 2])
    req [?f](p as *std::mem::MaybeUninit<T>)[..2 * int_of_const(typeid(N))] |-> ?xs &*& 0 <= int_of_const(typeid(N));
    ens [f](*p |-> ?buf) &*& flat_2xN::<T, N>(buf) == xs;
{
    std::mem::array_type_size_bound::<std::mem::MaybeUninit<T>, N>();
    std::mem::array_type_size_bound::<[std::mem::MaybeUninit<T>; N], 2>();
    let n = int_of_const(typeid(N));
    let pm = p as *std::mem::MaybeUninit<T>;
    array_split::<std::mem::MaybeUninit<T>>(pm, n);
    let p2 = p as *[std::mem::MaybeUninit<T>; N];
    array_to_Array::<std::mem::MaybeUninit<T>, N>(p2);
    array_to_Array::<std::mem::MaybeUninit<T>, N>(p2 + 1);
    let h0 = Array_of_elems::<std::mem::MaybeUninit<T>, N>(take(n, xs));
    let h1 = Array_of_elems::<std::mem::MaybeUninit<T>, N>(drop(n, xs));
    close [f]array::<[std::mem::MaybeUninit<T>; N]>(p2 + 2, 0, nil);
    close [f]array::<[std::mem::MaybeUninit<T>; N]>(p2 + 1, 1, cons(h1, nil));
    close [f]array::<[std::mem::MaybeUninit<T>; N]>(p2, 2, cons(h0, cons(h1, nil)));
    array_to_Array::<[std::mem::MaybeUninit<T>; N], 2>(p);
    std::mem::Array_elems_Array_of_elems::<[std::mem::MaybeUninit<T>; N], 2>(cons(h0, cons(h1, nil)));
    std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(take(n, xs));
    std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(drop(n, xs));
}

lem map_upcast_append<U0, U1>(xs: list<U0>, ys: list<U0>)
    req true;
    ens std::mem::map_upcast::<U0, U1>(append(xs, ys)) == append(std::mem::map_upcast::<U0, U1>(xs), std::mem::map_upcast::<U0, U1>(ys));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            map_upcast_append::<U0, U1>(xs0, ys);
        }
    }
}

lem foreach_append_mu<T>(xs: list<std::mem::MaybeUninit<T>>, ys: list<std::mem::MaybeUninit<T>>, t: thread_id_t)
    req foreach(xs, std::mem::maybe_uninit_init_own::<T>(t)) &*& foreach(ys, std::mem::maybe_uninit_init_own::<T>(t));
    ens foreach(append(xs, ys), std::mem::maybe_uninit_init_own::<T>(t));
{
    open foreach(xs, std::mem::maybe_uninit_init_own::<T>(t));
    match xs {
        nil => {}
        cons(x, xs0) => {
            foreach_append_mu::<T>(xs0, ys, t);
            close foreach(cons(x, append(xs0, ys)), std::mem::maybe_uninit_init_own::<T>(t));
        }
    }
}

lem close_mu_foreach_own<T>(xs: list<std::mem::MaybeUninit<T>>, t: thread_id_t)
    req true;
    ens foreach(xs, own::<std::mem::MaybeUninit<T>>(t));
{
    match xs {
        nil => {
            close foreach(nil, own::<std::mem::MaybeUninit<T>>(t));
        }
        cons(x, xs0) => {
            std::mem::close_MaybeUninit_own::<T>(t, x);
            close own::<std::mem::MaybeUninit<T>>(t)(x);
            close_mu_foreach_own::<T>(xs0, t);
            close foreach(cons(x, xs0), own::<std::mem::MaybeUninit<T>>(t));
        }
    }
}

lem close_mu_2xN_own<T, N>(buf: [[std::mem::MaybeUninit<T>; N]; 2], t: thread_id_t)
    req true;
    ens <[[std::mem::MaybeUninit<T>; N]; 2]>.own(t, buf);
{
    std::mem::length_Array_elems::<[std::mem::MaybeUninit<T>; N], 2>(buf);
    let hs = Array_elems::<[std::mem::MaybeUninit<T>; N], 2>(buf);
    match hs {
        nil => {}
        cons(h0, rest) => {
            match rest {
                nil => {}
                cons(h1, rest2) => {
                    match rest2 {
                        nil => {
                            close_mu_foreach_own::<T>(Array_elems::<std::mem::MaybeUninit<T>, N>(h0), t);
                            close Array_own::<std::mem::MaybeUninit<T>, N>()(t, h0);
                            close own::<[std::mem::MaybeUninit<T>; N]>(t)(h0);
                            close_mu_foreach_own::<T>(Array_elems::<std::mem::MaybeUninit<T>, N>(h1), t);
                            close Array_own::<std::mem::MaybeUninit<T>, N>()(t, h1);
                            close own::<[std::mem::MaybeUninit<T>; N]>(t)(h1);
                            close foreach(nil, own::<[std::mem::MaybeUninit<T>; N]>(t));
                            close foreach(cons(h1, nil), own::<[std::mem::MaybeUninit<T>; N]>(t));
                            close foreach(cons(h0, cons(h1, nil)), own::<[std::mem::MaybeUninit<T>; N]>(t));
                            close Array_own::<[std::mem::MaybeUninit<T>; N], 2>()(t, buf);
                        }
                        cons(h2, rest3) => {}
                    }
                }
            }
        }
    }
}

pred<T, N> <iter::adapters::map_windows::Buffer<T, N>>.own(t, s) =
    0 < int_of_const(typeid(N)) &*& 2 * int_of_const(typeid(N)) <= usize::MAX &*&
    0 <= s.start &*& s.start <= int_of_const(typeid(N)) &*&
    foreach(
        take(int_of_const(typeid(N)), drop(s.start, flat_2xN::<T, N>(s.buffer))),
        std::mem::maybe_uninit_init_own::<T>(t)
    );

lem iter::adapters::map_windows::Buffer_own_mono<T0, T1, N: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& iter::adapters::map_windows::Buffer_own::<T0, N>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& iter::adapters::map_windows::Buffer_own::<T1, N>(t, iter::adapters::map_windows::Buffer::<T1, N> { buffer: upcast(v.buffer), start: upcast(v.start) });
{
    open iter::adapters::map_windows::Buffer_own::<T0, N>(t, v);
    std::marker::upcast_refl::<usize>(v.start);
    std::mem::is_subtype_of_MaybeUninit::<T0, T1>();
    std::mem::is_subtype_of_Array::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>, N>();
    std::mem::upcast_Array::<[std::mem::MaybeUninit<T0>; N], [std::mem::MaybeUninit<T1>; N], 2>(v.buffer);
    std::mem::length_Array_elems::<[std::mem::MaybeUninit<T0>; N], 2>(v.buffer);
    match Array_elems::<[std::mem::MaybeUninit<T0>; N], 2>(v.buffer) {
        nil => {}
        cons(h0, rest) => {
            match rest {
                nil => {}
                cons(h1, rest2) => {
                    match rest2 {
                        nil => {
                            std::mem::upcast_Array::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>, N>(h0);
                            std::mem::upcast_Array::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>, N>(h1);
                            map_upcast_append::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(
                                Array_elems::<std::mem::MaybeUninit<T0>, N>(h0),
                                Array_elems::<std::mem::MaybeUninit<T0>, N>(h1)
                            );
                        }
                        cons(h2, rest3) => {}
                    }
                }
            }
        }
    }
    array::map_upcast_drop_comm::<T0, T1>(flat_2xN::<T0, N>(v.buffer), v.start);
    array::map_upcast_take_comm::<T0, T1>(drop(v.start, flat_2xN::<T0, N>(v.buffer)), int_of_const(typeid(N)));
    array::maybe_uninit_foreach_mono::<T0, T1>(take(int_of_const(typeid(N)), drop(v.start, flat_2xN::<T0, N>(v.buffer))), t);
    close iter::adapters::map_windows::Buffer_own::<T1, N>(t, iter::adapters::map_windows::Buffer::<T1, N> { buffer: upcast(v.buffer), start: upcast(v.start) });
}

lem iter::adapters::map_windows::Buffer_send<T, N: ?Sized>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<N>() &*& is_Send(typeid(iter::adapters::map_windows::Buffer<T, N>)) == true &*& iter::adapters::map_windows::Buffer_own::<T, N>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<N>() &*& iter::adapters::map_windows::Buffer_own::<T, N>(t1, v);
{
    open iter::adapters::map_windows::Buffer_own::<T, N>(t0, v);
    std::mem::is_Send_Array::<[std::mem::MaybeUninit<T>; N], 2>();
    std::mem::is_Send_Array::<std::mem::MaybeUninit<T>, N>();
    std::mem::is_Send_MaybeUninit::<T>();
    array::maybe_uninit_foreach_send::<T>(take(int_of_const(typeid(N)), drop(v.start, flat_2xN::<T, N>(v.buffer))), t0, t1);
    close iter::adapters::map_windows::Buffer_own::<T, N>(t1, v);
}

pred_ctor array_fbc<T>(t: thread_id_t, p: *T, n: usize)() =
    p[..n] |-> ?vs &*& foreach(vs, own::<T>(t));

lem share_array_full_borrow_m<T>(k: lifetime_t, t: thread_id_t, p: *T, dummy: list<i32>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, array_fbc::<T>(t, p, length(dummy))) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& array_share::<T>(k, t, p, length(dummy));
{
    match dummy {
        nil => {
            leak full_borrow(k, array_fbc::<T>(t, p, 0));
            close array_share::<T>(k, t, p, 0);
        }
        cons(u, dummy0) => {
            let n = length(dummy);
            produce_lem_ptr_chunk implies(array_fbc::<T>(t, p, n), sep(<T>.full_borrow_content(t, p), array_fbc::<T>(t, p + 1, n - 1)))() {
                open array_fbc::<T>(t, p, n)();
                open array::<T>(p, n, ?vs);
                assert *p |-> ?v0 &*& (p + 1)[..n - 1] |-> ?vs0;
                open foreach(cons(v0, vs0), own::<T>(t));
                open own::<T>(t)(v0);
                close_full_borrow_content::<T>(t, p);
                close array_fbc::<T>(t, p + 1, n - 1)();
                close sep(<T>.full_borrow_content(t, p), array_fbc::<T>(t, p + 1, n - 1))();
            } {
                produce_lem_ptr_chunk implies(sep(<T>.full_borrow_content(t, p), array_fbc::<T>(t, p + 1, n - 1)), array_fbc::<T>(t, p, n))() {
                    open sep(<T>.full_borrow_content(t, p), array_fbc::<T>(t, p + 1, n - 1))();
                    open_full_borrow_content::<T>(t, p);
                    assert *p |-> ?v0;
                    points_to_limits::<T>(p);
                    open array_fbc::<T>(t, p + 1, n - 1)();
                    assert (p + 1)[..n - 1] |-> ?vs0;
                    close own::<T>(t)(v0);
                    close array::<T>(p, n, cons(v0, vs0));
                    close foreach(cons(v0, vs0), own::<T>(t));
                    close array_fbc::<T>(t, p, n)();
                } {
                    full_borrow_implies(k, array_fbc::<T>(t, p, n), sep(<T>.full_borrow_content(t, p), array_fbc::<T>(t, p + 1, n - 1)));
                }
            }
            full_borrow_split_m(k, <T>.full_borrow_content(t, p), array_fbc::<T>(t, p + 1, n - 1));
            share_full_borrow_m::<T>(k, t, p);
            share_array_full_borrow_m::<T>(k, t, p + 1, dummy0);
            leak array_share::<T>(k, t, p + 1, n - 1);
            close array_share::<T>(k, t, p, n);
        }
    }
}

pred_ctor Buffer_meta_fbc<T, N>(l: *iter::adapters::map_windows::Buffer<T, N>, start: usize)(;) =
    (*l).start |-> start &*& iter::adapters::map_windows::struct_Buffer_padding::<T, N>(l)
    &*& (&(*l).buffer as *std::mem::MaybeUninit<T>)[..start] |-> ?_
    &*& ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start + int_of_const(typeid(N)))[..int_of_const(typeid(N)) - start] |-> ?_;

pred Buffer_shared<T, N>(k: lifetime_t, t: thread_id_t, l: *iter::adapters::map_windows::Buffer<T, N>) =
    0 < int_of_const(typeid(N)) &*& 2 * int_of_const(typeid(N)) <= usize::MAX
    &*& exists::<usize>(?start) &*& 0 <= start &*& start <= int_of_const(typeid(N))
    &*& 2 * int_of_const(typeid(N)) * std::mem::size_of::<std::mem::MaybeUninit<T>>() <= isize::MAX
    &*& pointer_within_limits(&(*l).buffer) == true
    &*& pointer_within_limits((&(*l).buffer as *std::mem::MaybeUninit<T>) + 2 * int_of_const(typeid(N))) == true
    &*& [_]frac_borrow(k, Buffer_meta_fbc::<T, N>(l, start))
    &*& [_]Array_share::<T, N>()(k, t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *[T; N]);

lem Buffer_full_borrow_to_shared<T, N>(k: lifetime_t, t: thread_id_t, l: *iter::adapters::map_windows::Buffer<T, N>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, iter::adapters::map_windows::Buffer_full_borrow_content::<T, N>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Buffer_shared::<T, N>(k, t, l);
{
    let n = int_of_const(typeid(N));
    let klong = open_full_borrow_strong_m(k, iter::adapters::map_windows::Buffer_full_borrow_content::<T, N>(t, l), q);
    open iter::adapters::map_windows::Buffer_full_borrow_content::<T, N>(t, l)();
    open iter::adapters::map_windows::Buffer_own::<T, N>(t, ?s);
    let start = s.start;
    open_points_to(l);
    flatten_2xN_mu::<T, N>(&(*l).buffer);
    assert (&(*l).buffer as *std::mem::MaybeUninit<T>)[..2 * n] |-> ?xs;
    array_split::<std::mem::MaybeUninit<T>>(&(*l).buffer as *std::mem::MaybeUninit<T>, start);
    array_split::<std::mem::MaybeUninit<T>>((&(*l).buffer as *std::mem::MaybeUninit<T>) + start, n);
    array::open_array_mu_init::<T>((&(*l).buffer as *std::mem::MaybeUninit<T>) + start, n, t);
    close Buffer_meta_fbc::<T, N>(l, start)();
    close array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n)();
    close sep(Buffer_meta_fbc::<T, N>(l, start), array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n))();
    produce_lem_ptr_chunk full_borrow_convert_strong(
        True,
        sep(Buffer_meta_fbc::<T, N>(l, start), array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n)),
        klong,
        iter::adapters::map_windows::Buffer_full_borrow_content::<T, N>(t, l)
    )() {
        open sep(Buffer_meta_fbc::<T, N>(l, start), array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n))();
        open Buffer_meta_fbc::<T, N>(l, start)();
        open array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n)();
        array::close_array_mu_init::<T>((&(*l).buffer as *std::mem::MaybeUninit<T>) + start, n, t);
        assert (&(*l).buffer as *std::mem::MaybeUninit<T>)[..start] |-> ?pre;
        assert ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start)[..n] |-> ?mid;
        assert ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start + n)[..n - start] |-> ?suf;
        array_join::<std::mem::MaybeUninit<T>>((&(*l).buffer as *std::mem::MaybeUninit<T>) + start);
        array_join::<std::mem::MaybeUninit<T>>(&(*l).buffer as *std::mem::MaybeUninit<T>);
        unflatten_2xN_mu::<T, N>(&(*l).buffer);
        assert (*l).buffer |-> ?buf1;
        close_points_to(l);
        array::take_drop_append_mid::<std::mem::MaybeUninit<T>>(pre, mid, suf);
        close iter::adapters::map_windows::Buffer_own::<T, N>(t, iter::adapters::map_windows::Buffer::<T, N> { buffer: buf1, start: start });
        close iter::adapters::map_windows::Buffer_full_borrow_content::<T, N>(t, l)();
    } {
        close_full_borrow_strong_m(klong, iter::adapters::map_windows::Buffer_full_borrow_content::<T, N>(t, l), sep(Buffer_meta_fbc::<T, N>(l, start), array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n)));
    }
    full_borrow_mono(klong, k, sep(Buffer_meta_fbc::<T, N>(l, start), array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n)));
    full_borrow_split_m(k, Buffer_meta_fbc::<T, N>(l, start), array_fbc::<T>(t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n));
    full_borrow_into_frac_m(k, Buffer_meta_fbc::<T, N>(l, start));
    share_array_full_borrow_m::<T>(k, t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *T, repeat(nat_of_int(n), 0));
    close Array_share::<T, N>()(k, t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *[T; N]);
    leak Array_share::<T, N>()(k, t, ((&(*l).buffer as *std::mem::MaybeUninit<T>) + start) as *[T; N]);
    close exists::<usize>(start);
    close Buffer_shared::<T, N>(k, t, l);
    leak Buffer_shared::<T, N>(k, t, l);
}

pred array_at_lft_end_tokens<T>(k: lifetime_t, p: *T, n: usize) =
    if n == 0 {
        true
    } else {
        points_to_at_lft_end_token::<T>(k, p) &*& array_at_lft_end_tokens::<T>(k, p + 1, n - 1)
    };

lem borrow_array_at_lft<T>(k: lifetime_t, p: *T, n: usize)
    req p[..n] |-> ?vs;
    ens array_at_lft::<T>(k, p, n, vs) &*& array_at_lft_end_tokens::<T>(k, p, n);
{
    open array::<T>(p, n, vs);
    if n == 0 {
        close array_at_lft::<T>(k, p, 0, nil);
        close array_at_lft_end_tokens::<T>(k, p, 0);
    } else {
        borrow_points_to_at_lft::<T>(k, p);
        borrow_array_at_lft::<T>(k, p + 1, n - 1);
        close array_at_lft::<T>(k, p, n, vs);
        close array_at_lft_end_tokens::<T>(k, p, n);
    }
}

lem borrow_array_at_lft_end<T>(k: lifetime_t, p: *T, n: usize)
    req array_at_lft_end_tokens::<T>(k, p, n) &*& [_]lifetime_dead_token(k) &*& pointer_within_limits(p) == true &*& 0 <= n;
    ens p[..n] |-?-> ?vs;
{
    open array_at_lft_end_tokens::<T>(k, p, n);
    if n == 0 {
        close array_::<T>(p, 0, nil);
    } else {
        borrow_points_to_at_lft_end::<T>(p);
        points_to__limits::<T>(p);
        borrow_array_at_lft_end::<T>(k, p + 1, n - 1);
        assert (p + 1)[..n - 1] |-?-> ?vs0;
        assert *p |-?-> ?v0;
        close array_::<T>(p, n, cons(v0, vs0));
    }
}
@*/

impl<I: Iterator, F, const N: usize> MapWindows<I, F, N> {
    pub(in crate::iter) const fn new(iter: I, f: F) -> Self {
        assert!(N != 0, "array in `Iterator::map_windows` must contain more than 0 elements");

        // Only ZST arrays' length can be so large.
        if I::Item::IS_ZST {
            assert!(
                N.checked_mul(2).is_some(),
                "array size of `Iterator::map_windows` is too large"
            );
        }

        Self { inner: MapWindowsInner::new(iter), f }
    }
}

impl<I: Iterator, const N: usize> MapWindowsInner<I, N> {
    #[inline]
    const fn new(iter: I) -> Self {
        Self { iter, buffer: None }
    }

    fn next_window(&mut self) -> Option<&[I::Item; N]> {
        match self.buffer {
            // It is the first time to advance. We collect
            // the first `N` items from `self.iter` to initialize `self.buffer`.
            None => self.buffer = Buffer::try_from_iter(&mut self.iter),
            Some(ref mut buffer) => match self.iter.next() {
                None => {
                    self.buffer.take();
                }
                // Advance the iterator. We first call `next` before changing our buffer
                // at all. This means that if `next` panics, our invariant is upheld and
                // our `Drop` impl drops the correct elements.
                Some(item) => buffer.push(item),
            },
        }
        self.buffer.as_ref().map(Buffer::as_array_ref)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let (lo, hi) = self.iter.size_hint();
        if self.buffer.is_some() {
            // If the first `N` items are already yielded by the inner iterator,
            // the size hint is then equal to the that of the inner iterator's.
            (lo, hi)
        } else {
            // If the first `N` items are not yet yielded by the inner iterator,
            // the first `N` elements should be counted as one window, so both bounds
            // should subtract `N - 1`.
            (lo.saturating_sub(N - 1), hi.map(|hi| hi.saturating_sub(N - 1)))
        }
    }
}

impl<T, const N: usize> Buffer<T, N> {
    fn try_from_iter(iter: &mut impl Iterator<Item = T>) -> Option<Self> {
        let first_half = crate::array::iter_next_chunk(iter).ok()?;
        let buffer =
            [MaybeUninit::new(first_half).transpose(), [const { MaybeUninit::uninit() }; N]];
        Some(Self { buffer, start: 0 })
    }

    #[inline]
    fn buffer_ptr(&self) -> *const MaybeUninit<T>
    //@ req [?f]ref_initialized(&(*self).buffer) &*& pointer_within_limits(&(*self).buffer) == true;
    //@ ens [f]ref_initialized(&(*self).buffer) &*& result == &(*self).buffer as *std::mem::MaybeUninit<T>;
    {
        //@ reborrow_ref_(&(*self).buffer);
        self.buffer.as_ptr().cast()
    }

    #[inline]
    fn buffer_mut_ptr(&mut self) -> *mut MaybeUninit<T>
    //@ req pointer_within_limits(&(*self).buffer) == true;
    //@ ens result == &(*self).buffer as *std::mem::MaybeUninit<T>;
    {
        self.buffer.as_mut_ptr().cast()
    }

    #[inline]
    fn as_array_ref(&self) -> &[T; N]
    //@ req thread_token(?t) &*& type_interp::<[T; N]>() &*& [_]Buffer_shared::<T, N>(?k, t, self) &*& [_]frac_borrow(k, ref_initialized_(self)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& type_interp::<[T; N]>() &*& [_]Array_share::<T, N>()(k, t, result) &*& [_]frac_borrow(k, ref_initialized_(result)) &*& [q]lifetime_token(k);
    {
        //@ open [_]Buffer_shared::<T, N>(k, t, self);
        //@ open exists::<usize>(?start);
        //@ open_frac_borrow(k, Buffer_meta_fbc::<T, N>(self, start), q / 2);
        //@ open [?f_meta]Buffer_meta_fbc::<T, N>(self, start)();
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(self.start + N <= 2 * N) { //~allow_dead_code
                std::panicking::panic("assertion failed: self.start + N <= 2 * N"); //~allow_dead_code
            } //~allow_dead_code
        } //~allow_dead_code

        //@ open_frac_borrow(k, ref_initialized_(self), q / 4);
        //@ open [?f_init]ref_initialized_::<iter::adapters::map_windows::Buffer<T, N>>(self)();
        //@ iter::adapters::map_windows::open_ref_initialized_Buffer::<T, N>(self);
        //@ let arr_ptr = ((&(*self).buffer as *std::mem::MaybeUninit<T>) + start) as *[T; N];
        //@ let r = precreate_ref::<[T; N]>(arr_ptr);
        //@ init_ref_share::<[T; N]>(k, t, r);
        //@ open_frac_borrow(k, ref_initialized_(r), q / 8);
        //@ open [?f_r]ref_initialized_::<[T; N]>(r)();
        // SAFETY: our invariant guarantees these elements are initialized.
        let res = unsafe { &*self.buffer_ptr().add(self.start).cast() };
        //@ close [f_r]ref_initialized_::<[T; N]>(r)();
        //@ close_frac_borrow(f_r, ref_initialized_(r));
        //@ iter::adapters::map_windows::close_ref_initialized_Buffer::<T, N>(self);
        //@ close [f_init]ref_initialized_::<iter::adapters::map_windows::Buffer<T, N>>(self)();
        //@ close_frac_borrow(f_init, ref_initialized_(self));
        //@ close [f_meta]Buffer_meta_fbc::<T, N>(self, start)();
        //@ close_frac_borrow(f_meta, Buffer_meta_fbc::<T, N>(self, start));
        res
    }

    #[inline]
    fn as_uninit_array_mut(&mut self) -> &mut MaybeUninit<[T; N]>
    //@ req thread_token(?t) &*& 0 < int_of_const(typeid(N)) &*& 2 * int_of_const(typeid(N)) <= usize::MAX &*& *self |-> ?s &*& 0 <= s.start &*& s.start <= int_of_const(typeid(N));
    //@ ens thread_token(t) &*& (*self).start |-> s.start &*& iter::adapters::map_windows::struct_Buffer_padding::<T, N>(self) &*& (&(*self).buffer as *std::mem::MaybeUninit<T>)[..s.start] |-> ?_ &*& ((&(*self).buffer as *std::mem::MaybeUninit<T>) + s.start + int_of_const(typeid(N)))[..int_of_const(typeid(N)) - s.start] |-> ?_ &*& *result |-> ?_ &*& result == ((&(*self).buffer as *std::mem::MaybeUninit<T>) + s.start) as *std::mem::MaybeUninit<[T; N]>;
    {
        //@ open_points_to(self);
        //@ let n = int_of_const(typeid(N));
        //@ let start = s.start;
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(self.start + N <= 2 * N) { //~allow_dead_code
                std::panicking::panic("assertion failed: self.start + N <= 2 * N"); //~allow_dead_code
            } //~allow_dead_code
        } //~allow_dead_code

        //@ flatten_2xN_mu::<T, N>(&(*self).buffer);
        //@ let buf_p = &(*self).buffer as *std::mem::MaybeUninit<T>;
        //@ array_split::<std::mem::MaybeUninit<T>>(buf_p, start);
        //@ array_split::<std::mem::MaybeUninit<T>>(buf_p + start, n);
        //@ array_to_array_::<std::mem::MaybeUninit<T>>(buf_p + start);
        //@ array__to_u8s_::<std::mem::MaybeUninit<T>>(buf_p + start, n);
        //@ from_u8s_::<std::mem::MaybeUninit<[T; N]>>((buf_p + start) as *std::mem::MaybeUninit<[T; N]>);
        //@ std::mem::MaybeUninit__to_MaybeUninit::<[T; N]>((buf_p + start) as *std::mem::MaybeUninit<[T; N]>);
        // SAFETY: our invariant guarantees these elements are in bounds.
        unsafe { &mut *self.buffer_mut_ptr().add(self.start).cast() }
    }

    /// Pushes a new item `next` to the back, and pops the front-most one.
    ///
    /// All the elements will be shifted to the front end when pushing reaches
    /// the back end.
    fn push(&mut self, next: T)
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <iter::adapters::map_windows::Buffer<T, N>>.own(t, s0) &*& <T>.own(t, next);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <iter::adapters::map_windows::Buffer<T, N>>.own(t, s1);
    {
        //@ open <iter::adapters::map_windows::Buffer<T, N>>.own(t, s0);
        //@ open_points_to(self);
        //@ let n = int_of_const(typeid(N));
        //@ let start0 = s0.start;
        //@ flatten_2xN_mu::<T, N>(&(*self).buffer);
        //@ assert array::<std::mem::MaybeUninit<T>>(?bp, 2 * n, ?xs0);
        let buffer_mut_ptr = self.buffer_mut_ptr();
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(self.start + N <= 2 * N) { //~allow_dead_code
                std::panicking::panic("assertion failed: self.start + N <= 2 * N"); //~allow_dead_code
            } //~allow_dead_code
        } //~allow_dead_code

        let to_drop = if self.start == N {
            // We have reached the end of our buffer and have to copy
            // everything to the start. Example layout for N = 3.
            //
            //    0   1   2   3   4   5            0   1   2   3   4   5
            //  ┌───┬───┬───┬───┬───┬───┐        ┌───┬───┬───┬───┬───┬───┐
            //  │ - │ - │ - │ a │ b │ c │   ->   │ b │ c │ n │ - │ - │ - │
            //  └───┴───┴───┴───┴───┴───┘        └───┴───┴───┴───┴───┴───┘
            //                ↑                    ↑
            //              start                start

            // SAFETY: the two pointers are valid for reads/writes of N -1
            // elements because our array's size is semantically 2 * N. The
            // regions also don't overlap for the same reason.
            //
            // We leave the old elements in place. As soon as `start` is set
            // to 0, we treat them as uninitialized and treat their copies
            // as initialized.
            //@ array_split::<std::mem::MaybeUninit<T>>(bp, n);
            //@ array_split::<std::mem::MaybeUninit<T>>(bp, n - 1);
            //@ array_split::<std::mem::MaybeUninit<T>>(bp + n, 1);
            //@ open array::<std::mem::MaybeUninit<T>>(bp + n, 1, ?a_list);
            //@ open array::<std::mem::MaybeUninit<T>>(bp + n + 1, 0, _);
            //@ assert (bp + n + 1)[..n - 1] |-> ?tail_vs;
            //@ open array::<std::mem::MaybeUninit<T>>(bp + n - 1, 1, _);
            //@ open array::<std::mem::MaybeUninit<T>>(bp + n, 0, _);
            //@ open foreach(take(n, drop(n, xs0)), std::mem::maybe_uninit_init_own::<T>(t));
            //@ array_to_array_::<std::mem::MaybeUninit<T>>(bp);
            let to_drop = unsafe {
                ptr::copy_nonoverlapping(buffer_mut_ptr.add(self.start + 1), buffer_mut_ptr, N - 1);
                (*buffer_mut_ptr.add(N - 1)).write(next);
                buffer_mut_ptr.add(self.start)
            };
            self.start = 0;
            /*@ {
                let mu_next = std::mem::MaybeUninit::new(next);
                close std::mem::maybe_uninit_init_own::<T>(t)(mu_next);
                close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
                close foreach(cons(mu_next, nil), std::mem::maybe_uninit_init_own::<T>(t));
                foreach_append_mu::<T>(tail_vs, cons(mu_next, nil), t);
                close array::<std::mem::MaybeUninit<T>>(bp + n, 0, nil);
                close array::<std::mem::MaybeUninit<T>>(bp + n - 1, 1, cons(mu_next, nil));
                array_join::<std::mem::MaybeUninit<T>>(bp);
            } @*/
            to_drop
        } else {
            // SAFETY: `self.start` is < N as guaranteed by the invariant
            // plus the check above. Even if the drop at the end panics,
            // the invariant is upheld.
            //
            // Example layout for N = 3:
            //
            //    0   1   2   3   4   5            0   1   2   3   4   5
            //  ┌───┬───┬───┬───┬───┬───┐        ┌───┬───┬───┬───┬───┬───┐
            //  │ - │ a │ b │ c │ - │ - │   ->   │ - │ - │ b │ c │ n │ - │
            //  └───┴───┴───┴───┴───┴───┘        └───┴───┴───┴───┴───┴───┘
            //        ↑                                    ↑
            //      start                                start
            //
            //@ array_split::<std::mem::MaybeUninit<T>>(bp, start0);
            //@ array_split::<std::mem::MaybeUninit<T>>(bp + start0, n);
            //@ array_split::<std::mem::MaybeUninit<T>>(bp + start0, 1);
            //@ open array::<std::mem::MaybeUninit<T>>(bp + start0, 1, ?a_list);
            //@ open array::<std::mem::MaybeUninit<T>>(bp + start0 + 1, 0, _);
            //@ assert (bp + start0 + 1)[..n - 1] |-> ?tail_vs;
            //@ array_split::<std::mem::MaybeUninit<T>>(bp + start0 + n, 1);
            //@ open array::<std::mem::MaybeUninit<T>>(bp + start0 + n, 1, _);
            //@ open array::<std::mem::MaybeUninit<T>>(bp + start0 + n + 1, 0, _);
            //@ open foreach(take(n, drop(start0, xs0)), std::mem::maybe_uninit_init_own::<T>(t));
            let to_drop = unsafe {
                (*buffer_mut_ptr.add(self.start + N)).write(next);
                buffer_mut_ptr.add(self.start)
            };
            self.start += 1;
            /*@ {
                let mu_next = std::mem::MaybeUninit::new(next);
                close std::mem::maybe_uninit_init_own::<T>(t)(mu_next);
                close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
                close foreach(cons(mu_next, nil), std::mem::maybe_uninit_init_own::<T>(t));
                foreach_append_mu::<T>(tail_vs, cons(mu_next, nil), t);
                close array::<std::mem::MaybeUninit<T>>(bp + start0 + n + 1, 0, nil);
                close array::<std::mem::MaybeUninit<T>>(bp + start0 + n, 1, cons(mu_next, nil));
                array_join::<std::mem::MaybeUninit<T>>(bp + start0 + 1);
            } @*/
            to_drop
        };

        //@ assert *to_drop |-> ?a_drop &*& std::mem::maybe_uninit_init_own::<T>(t)(a_drop);
        //@ open std::mem::maybe_uninit_init_own::<T>(t)(a_drop);
        //@ std::mem::open_MaybeUninit::<T>(to_drop);
        // SAFETY: the index is valid and this is element `a` in the
        // diagram above and has not been dropped yet.
        unsafe { ptr::drop_in_place(to_drop.cast_init()) };
        /*@ {
            std::mem::close_MaybeUninit_::<T>(to_drop);
            assert *to_drop |-> ?a_uninit;
            close array::<std::mem::MaybeUninit<T>>(to_drop + 1, 0, nil);
            close array::<std::mem::MaybeUninit<T>>(to_drop, 1, cons(a_uninit, nil));
            if start0 == n {
                assert bp[..n] |-> ?win_vs;
                assert (bp + n + 1)[..n - 1] |-> ?suf_vs;
                array_join::<std::mem::MaybeUninit<T>>(bp + n);
                array_join::<std::mem::MaybeUninit<T>>(bp);
                unflatten_2xN_mu::<T, N>(&(*self).buffer);
                assert (*self).buffer |-> ?buf1;
                close_points_to(self);
                array::take_append_len::<std::mem::MaybeUninit<T>>(win_vs, cons(a_uninit, suf_vs));
                close <iter::adapters::map_windows::Buffer<T, N>>.own(t, iter::adapters::map_windows::Buffer::<T, N> { buffer: buf1, start: 0 });
            } else {
                assert bp[..start0] |-> ?pre0;
                assert (bp + start0 + 1)[..n] |-> ?win_vs;
                assert (bp + start0 + 1 + n)[..n - start0 - 1] |-> ?suf_vs;
                array_join::<std::mem::MaybeUninit<T>>(bp + start0 + 1);
                array_join::<std::mem::MaybeUninit<T>>(bp);
                assert bp[..start0 + 1] |-> ?pre1;
                array_join::<std::mem::MaybeUninit<T>>(bp);
                unflatten_2xN_mu::<T, N>(&(*self).buffer);
                assert (*self).buffer |-> ?buf1;
                close_points_to(self);
                array::take_drop_append_mid::<std::mem::MaybeUninit<T>>(pre1, win_vs, suf_vs);
                close <iter::adapters::map_windows::Buffer<T, N>>.own(t, iter::adapters::map_windows::Buffer::<T, N> { buffer: buf1, start: start0 + 1 });
            }
        } @*/
    }
}

impl<T: Clone, const N: usize> Clone for Buffer<T, N> {
    fn clone(&self) -> Self {
        // Use `ManuallyDrop` until buffer is fully written to avoid dropping uninitialized elements on panic.
        // (See `Buffer` rustdoc for safety invariant)
        let mut buffer = ManuallyDrop::new(Buffer {
            buffer: [[const { MaybeUninit::uninit() }; N], [const { MaybeUninit::uninit() }; N]],
            start: self.start,
        });

        // `clone()` could panic; `ManuallyDrop` guards against that.
        buffer.as_uninit_array_mut().write(self.as_array_ref().clone());

        // We initialized the buffer above, so we are good now
        ManuallyDrop::into_inner(buffer)
    }
}

impl<I, const N: usize> Clone for MapWindowsInner<I, N>
where
    I: Iterator + Clone,
    I::Item: Clone,
{
    fn clone(&self) -> Self {
        Self { iter: self.iter.clone(), buffer: self.buffer.clone() }
    }
}

impl<T, const N: usize> Drop for Buffer<T, N> {
    fn drop(&mut self) {
        //@ open_full_borrow_content(_t, self);
        //@ open <iter::adapters::map_windows::Buffer<T, N>>.own(_t, ?s);
        //@ open_points_to(self);
        //@ let n = int_of_const(typeid(N));
        //@ let start = s.start;
        //@ flatten_2xN_mu::<T, N>(&(*self).buffer);
        //@ array_split::<std::mem::MaybeUninit<T>>(&(*self).buffer as *std::mem::MaybeUninit<T>, start);
        //@ array_split::<std::mem::MaybeUninit<T>>((&(*self).buffer as *std::mem::MaybeUninit<T>) + start, n);
        //@ array::open_array_mu_init::<T>((&(*self).buffer as *std::mem::MaybeUninit<T>) + start, n, _t);
        //@ let k = begin_lifetime();
        //@ borrow_array_at_lft::<T>(k, ((&(*self).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n);
        // SAFETY: our invariant guarantees that N elements starting from
        // `self.start` are initialized. We drop them here.
        unsafe {
            let initialized_part: *mut [T] =
                self.buffer_mut_ptr().add(self.start).cast::<T>().cast_slice(N);
            //@ assert array_at_lft::<T>(k, initialized_part as *T, n, ?ts);
            //@ close_points_to_slice_at_lft::<T>(initialized_part);
            //@ open_points_to_at_lft::<[T]>(initialized_part, 1/2);
            //@ close <[T]>.own(_t, slice_of_elems(ts));
            ptr::drop_in_place(initialized_part);
            //@ close_points_to_at_lft_::<[T]>(initialized_part);
            //@ end_lifetime(k);
            //@ leak points_to_at_lft_::<[T]>(k, initialized_part, _);
            //@ borrow_array_at_lft_end::<T>(k, ((&(*self).buffer as *std::mem::MaybeUninit<T>) + start) as *T, n);
            //@ std::mem::array__to_array_MaybeUninit::<T>(((&(*self).buffer as *std::mem::MaybeUninit<T>) + start) as *T);
            //@ array_join::<std::mem::MaybeUninit<T>>((&(*self).buffer as *std::mem::MaybeUninit<T>) + start);
            //@ array_join::<std::mem::MaybeUninit<T>>(&(*self).buffer as *std::mem::MaybeUninit<T>);
            //@ unflatten_2xN_mu::<T, N>(&(*self).buffer);
            //@ assert (*self).buffer |-> ?buf_end;
            //@ close_mu_2xN_own::<T, N>(buf_end, _t);
            //@ close usize_own(_t, start);
        }
    }
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, R, const N: usize> Iterator for MapWindows<I, F, N>
where
    I: Iterator,
    F: FnMut(&[I::Item; N]) -> R,
{
    type Item = R;

    fn next(&mut self) -> Option<Self::Item> {
        let window = self.inner.next_window()?;
        let out = (self.f)(window);
        Some(out)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, R, const N: usize> FusedIterator for MapWindows<I, F, N>
where
    I: FusedIterator,
    F: FnMut(&[I::Item; N]) -> R,
{
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, R, const N: usize> ExactSizeIterator for MapWindows<I, F, N>
where
    I: ExactSizeIterator,
    F: FnMut(&[I::Item; N]) -> R,
{
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I: Iterator + fmt::Debug, F, const N: usize> fmt::Debug for MapWindows<I, F, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MapWindows").field("iter", &self.inner.iter).finish()
    }
}

#[unstable(feature = "iter_map_windows", issue = "87155")]
impl<I, F, const N: usize> Clone for MapWindows<I, F, N>
where
    I: Iterator + Clone,
    F: Clone,
    I::Item: Clone,
{
    fn clone(&self) -> Self {
        Self { f: self.f.clone(), inner: self.inner.clone() }
    }
}

#[unstable(feature = "ub_checks", issue = "none")]
impl<T, const N: usize> Invariant for Buffer<T, N> {
    fn is_safe(&self) -> bool {
        self.start + N <= 2 * N
    }
}
