#![feature(vf, lang_items, stmt_expr_attributes, no_core, rustc_attrs, staged_api)]
#![no_core]
#![allow(
    internal_features,
    unused_imports,
    dead_code,
    unused_variables,
    unused_unsafe,
    unsafe_op_in_unsafe_fn,
    unused_braces
)]
#![unstable(feature = "vf", issue = "none")]
extern crate vf_core_deps;
use vf_core_deps::*;
mod core {
    pub mod marker {
        #[lang = "phantom_data"]
        pub struct PhantomData<T: ?vf_core_deps::Sized>;
        pub trait Sized: vf_core_deps::Sized {}
        impl<T> Sized for T {}
    }
    pub mod mem {
        pub use vf_core_deps::intrinsics::{size_of, transmute};
        pub trait SizedTypeProperties: vf_core_deps::Sized {
            const IS_ZST: bool = size_of::<Self>() == 0;
        }
        impl<T> SizedTypeProperties for T {}
    }
}
/*@
// All products below are mathematical. The executable multiplications have
// separate range obligations, including the checked overflow paths.
fix ceil_chunks(l: usize, s: usize) -> usize {
    if l % s == 0 { l / s } else { l / s + 1 }
}

fix chunks(l: usize, s: usize, exact: bool) -> usize {
    if exact { l / s } else { ceil_chunks(l, s) }
}

fix chunk_start(l: usize, s: usize, i: usize, rev: bool) -> usize {
    if rev { if l - i*s < s { 0 } else { l - i*s - s } } else { i*s }
}

fix chunk_end(l: usize, s: usize, i: usize, rev: bool) -> usize {
    if rev { l - i*s } else { if l - i*s < s { l } else { i*s + s } }
}

lem chunk_counts(l: usize, s: usize)
    req 0 <= l &*& l <= usize::MAX &*& 0 < s;
    ens 0 <= l/s &*& 0 <= l%s &*& l%s < s &*& l == l/s*s + l%s &*&
        0 <= ceil_chunks(l,s) &*& ceil_chunks(l,s) <= l &*&
        (ceil_chunks(l,s) == 0) == (l == 0) &*&
        l <= ceil_chunks(l,s)*s &*& (ceil_chunks(l,s)-1)*s < l;
{
    div_rem_nonneg(l,s);
    mul_mono_l(1,s,l/s);
    if l%s == 0 {} else {}
}

lem partial_index(l: usize, s: usize, i: usize)
    req 0 <= l &*& l <= usize::MAX &*& 0 < s &*& 0 <= i;
    ens 0 <= i*s &*& (i*s <= usize::MAX && i*s < l) == (i < ceil_chunks(l,s));
{
    chunk_counts(l,s);
    mul_mono_l(0,i,s);
    if i < ceil_chunks(l,s) {
        mul_mono_l(i,ceil_chunks(l,s)-1,s);
    } else {
        mul_mono_l(ceil_chunks(l,s),i,s);
    }
}

lem exact_index(l: usize, s: usize, i: usize)
    req 0 <= l &*& l <= usize::MAX &*& 0 < s &*& 0 <= i;
    ens 0 <= i*s &*& (s <= l && i*s <= usize::MAX && i*s <= l-s) == (i < l/s);
{
    chunk_counts(l,s);
    mul_mono_l(0,i,s);
    if i < l/s { mul_mono_l(i+1,l/s,s); }
    else { mul_mono_l(l/s,i,s); }
}

lem chunk_bounds(l: usize, s: usize, i: usize, rev: bool, exact: bool)
    req 0 <= l &*& l <= usize::MAX &*& 0 < s &*& 0 <= i &*& i < chunks(l,s,exact);
    ens 0 <= i*s &*& i*s < l &*& (!exact || i*s+s <= l) &*&
        0 <= chunk_start(l,s,i,rev) &*& chunk_start(l,s,i,rev) < chunk_end(l,s,i,rev) &*&
        chunk_end(l,s,i,rev) <= l &*&
        chunk_end(l,s,i,rev) - chunk_start(l,s,i,rev) == (if l-i*s < s { l-i*s } else { s });
{
    if exact { exact_index(l,s,i); } else { partial_index(l,s,i); }
    if rev {} else {}
}

lem chunk_pair(l: usize, s: usize, j: usize, k: usize, rev: bool, exact: bool)
    req 0 <= l &*& l <= usize::MAX &*& 0 < s &*& 0 <= j &*& 0 <= k &*&
        j < chunks(l,s,exact) &*& k < chunks(l,s,exact) &*& j != k;
    ens 0 <= chunk_start(l,s,j,rev) &*& chunk_end(l,s,j,rev) <= l &*&
        0 <= chunk_start(l,s,k,rev) &*& chunk_end(l,s,k,rev) <= l &*&
        (if (j < k) == rev { chunk_end(l,s,k,rev) <= chunk_start(l,s,j,rev) }
         else { chunk_end(l,s,j,rev) <= chunk_start(l,s,k,rev) });
{
    chunk_bounds(l,s,j,rev,exact);
    chunk_bounds(l,s,k,rev,exact);
    if j < k { mul_mono_l(j+1,k,s); }
    else { mul_mono_l(k+1,j,s); }
    if rev {} else {}
}

// In an exact iterator, l is the length of v, excluding the remainder.
// In slice coordinates v starts at base and rem is on the opposite side.
lem chunk_with_back(l: usize, s: usize, j: usize, rev: bool, exact: bool, rem: usize)
    req 0 <= l &*& 0 < s &*& 0 <= rem &*& rem < s &*& l+rem <= usize::MAX &*&
        (if exact { l%s == 0 } else { rem == 0 }) &*& 0 <= j &*& j < chunks(l,s,exact)-1;
    ens (if rev { chunk_end(l,s,chunks(l,s,exact)-1,rev) <= chunk_start(l,s,j,rev) }
         else { chunk_end(l,s,j,rev) <= chunk_start(l,s,chunks(l,s,exact)-1,rev) }) &*&
        (if rev { rem <= rem + chunk_start(l,s,j,rev) &*& rem <= rem + chunk_start(l,s,chunks(l,s,exact)-1,rev) }
         else { chunk_end(l,s,j,rev) <= l &*& chunk_end(l,s,chunks(l,s,exact)-1,rev) <= l }) &*&
        chunks((chunks(l,s,exact)-1)*s,s,exact) == chunks(l,s,exact)-1;
{
    let k = chunks(l,s,exact)-1;
    chunk_pair(l,s,j,k,rev,exact);
    mul_mono_l(0,k,s);
    div_rem_nonneg_unique(k*s,s,k,0);
}
@*/
/*@

lem scale_bytes(n: usize, s: usize, a: usize)
    req 0 <= n &*& 0 <= a;
    ens (n*s)*a == n*(s*a);
{
    let j = 0;
    while j < n
        inv 0 <= j &*& j <= n &*& (j*s)*a == j*(s*a);
        decreases n-j;
    {
        mul_mono_l((j+1)*s,j*s+s,a);
        mul_mono_l(j*s+s,(j+1)*s,a);
        j = j+1;
    }
}

lem subregion<T>(p: *T, n: usize, i: usize, w: usize)
    req vf_core_deps::region(p,n) == true &*& 0 <= i &*& 0 <= w &*& i+w <= n;
    ens p+0 == p &*& (std::mem::size_of::<T>() != 0 || p+i == p) &*& vf_core_deps::region(p+i,w) == true &*& (p+i)+w == p+(i+w);
{
    let a = std::mem::align_of::<T>();
    let s = std::mem::size_of::<T>();
    mul_mono_l(0,i,s);
    if s == 0 { mul_mono_l(s,0,i); mul_mono_l(0,s,i); assert p+i == p; }
    mul_mono_l(0,w,s);
    mul_mono_l(i+w,n,s);
    mul_mono_l(w,n,s);
    div_rem_nonneg(p as usize,a);
    size_align::<T>();
    div_rem_nonneg(s,a);
    scale_bytes(i,s/a,a);
    div_rem_nonneg_unique(p as usize+i*s,a,p as usize/a+i*(s/a),0);
}

lem live_subregion<T>(k: lifetime_t, p: *T, n: usize, i: usize, w: usize)
    req vf_core_deps::region(p,n) == true &*& [_]vf_core_deps::live_alloc(k,p,n) &*&
        0 <= i &*& 0 <= w &*& i+w <= n;
    ens p+0 == p &*& (std::mem::size_of::<T>() != 0 || p+i == p) &*& (p+i)+w == p+(i+w) &*&
        vf_core_deps::region(p+i,w) == true &*& [_]vf_core_deps::live_alloc(k,p+i,w);
{
    subregion(p,n,i,w);
    vf_core_deps::live_alloc_subregion(k,p,n,i,w);
}

// Ownership is linear, also at size zero. No element is copied or read.

lem slice_to_cells<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    req full_borrow(k, <[T]>.full_borrow_content(t,s)) &*& vf_core_deps::region(vf_core_deps::data(s),s.len()) == true;
    ens full_borrow(k, vf_core_deps::cells(t,vf_core_deps::data(s),s.len())) &*&
        [_]vf_core_deps::live_alloc(k,vf_core_deps::data(s),s.len());
{
    let a = <[T]>.full_borrow_content(t,s);
    let b = vf_core_deps::cells(t,vf_core_deps::data(s),s.len());
    produce_lem_ptr_chunk implies(a,b)() {
        open slice_full_borrow_content::<T>(t,s)();
        close vf_core_deps::cells::<T>(t,vf_core_deps::data(s),s.len())();
    } {
        produce_lem_ptr_chunk implies(b,a)() {
            open vf_core_deps::cells::<T>(t,vf_core_deps::data(s),s.len())();
            close slice_full_borrow_content::<T>(t,s)();
        } { full_borrow_implies(k,a,b); }
    }
    vf_core_deps::borrow_live_alloc(k,t,vf_core_deps::data(s),s.len());
}

lem cells_to_slice<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    req full_borrow(k, vf_core_deps::cells(t,vf_core_deps::data(s),s.len()));
    ens full_borrow(k, <[T]>.full_borrow_content(t,s));
{
    let a = <[T]>.full_borrow_content(t,s);
    let b = vf_core_deps::cells(t,vf_core_deps::data(s),s.len());
    produce_lem_ptr_chunk implies(a,b)() {
        open slice_full_borrow_content::<T>(t,s)();
        close vf_core_deps::cells::<T>(t,vf_core_deps::data(s),s.len())();
    } {
        produce_lem_ptr_chunk implies(b,a)() {
            open vf_core_deps::cells::<T>(t,vf_core_deps::data(s),s.len())();
            close slice_full_borrow_content::<T>(t,s)();
        } { full_borrow_implies(k,b,a); }
    }
}

lem split_cells<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)
    nonghost_callers_only
    req full_borrow(k,vf_core_deps::cells(t,p,n)) &*& 0 <= i &*& i <= n;
    ens full_borrow(k,vf_core_deps::cells(t,p,i)) &*& full_borrow(k,vf_core_deps::cells(t,p+i,n-i));
{
    let a = vf_core_deps::cells(t,p,n);
    let b = vf_core_deps::cells(t,p,i);
    let c = vf_core_deps::cells(t,p+i,n-i);
    produce_lem_ptr_chunk implies(a,sep(b,c))() {
        open vf_core_deps::cells::<T>(t,p,n)();
        assert p[..n] |-> ?xs;
        array_split(p,i);
        foreach_split(xs,own::<T>(t),i);
        close vf_core_deps::cells::<T>(t,p,i)();
        close vf_core_deps::cells::<T>(t,p+i,n-i)();
        close sep(b,c)();
    } {
        produce_lem_ptr_chunk implies(sep(b,c),a)() {
            open sep(b,c)();
            open vf_core_deps::cells::<T>(t,p,i)();
            open vf_core_deps::cells::<T>(t,p+i,n-i)();
            assert p[..i] |-> ?xs;
            assert (p+i)[..n-i] |-> ?ys;
            foreach_append(xs,ys);
            array_join(p);
            close vf_core_deps::cells::<T>(t,p,n)();
        } { full_borrow_implies(k,a,sep(b,c)); }
    }
    full_borrow_split(k,b,c);
}

lem one_cell<T>(k: lifetime_t, t: thread_id_t, p: *T)
    req full_borrow(k,vf_core_deps::cells(t,p,1));
    ens full_borrow(k,<T>.full_borrow_content(t,p));
{
    let a = vf_core_deps::cells(t,p,1);
    let b = <T>.full_borrow_content(t,p);
    produce_lem_ptr_chunk implies(a,b)() {
        open vf_core_deps::cells::<T>(t,p,1)();
        open array(p,1,?xs);
        open array(p+1,0,_);
        open foreach(xs,own::<T>(t));
        open own::<T>(t)(_);
        open foreach(nil,own::<T>(t));
        close_full_borrow_content(t,p);
    } {
        produce_lem_ptr_chunk implies(b,a)() {
            open_full_borrow_content(t,p);
            assert *p |-> ?x;
            points_to_limits(p);
            close array(p+1,0,nil);
            close array(p,1,cons(x,nil));
            close foreach(nil,own::<T>(t));
            close own::<T>(t)(x);
            close foreach(cons(x,nil),own::<T>(t));
            close vf_core_deps::cells::<T>(t,p,1)();
        } { full_borrow_implies(k,a,b); }
    }
}

lem share_cells<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)
    nonghost_callers_only
    req 0 <= n &*& full_borrow(k,vf_core_deps::cells(t,p,n)) &*& [?q]lifetime_token(k) &*& type_interp::<T>();
    ens [_]array_share(k,t,p,n) &*& [q]lifetime_token(k) &*& type_interp::<T>();
{
    let i = 0;
    while true
        req 0 <= i &*& i <= n &*& full_borrow(k,vf_core_deps::cells(t,p+i,n-i)) &*& [q]lifetime_token(k) &*& type_interp::<T>();
        ens [_]array_share(k,t,p+old_i,n-old_i) &*& [q]lifetime_token(k) &*& type_interp::<T>();
        decreases n-i;
    {
        if i == n {
            leak full_borrow(k,vf_core_deps::cells(t,p+i,0));
            close array_share(k,t,p+i,0);
            leak array_share(k,t,p+i,0);
            break;
        }
        split_cells(k,t,p+i,n-i,1);
        one_cell(k,t,p+i);
        share_full_borrow(k,t,p+i);
        i = i+1;
        recursive_call();
        close array_share(k,t,p+old_i,n-old_i);
        leak array_share(k,t,p+old_i,n-old_i);
    }
}

lem slice_shared<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize, w: usize)
    req [_]array_share(k,t,p,n) &*& 0 <= i &*& 0 <= w &*& i+w <= n;
    ens [_]array_share(k,t,p+i,w);
{
    let j = 0;
    while j < i
        inv 0 <= j &*& j <= i &*& [_]array_share(k,t,p+j,n-j);
        decreases i-j;
    {
        open [_]array_share(k,t,p+j,n-j);
        j = j+1;
    }
    while true
        req i <= j &*& j <= i+w &*& [_]array_share(k,t,p+j,n-j);
        ens [_]array_share(k,t,p+old_j,i+w-old_j);
        decreases i+w-j;
    {
        if j == i+w {
            close array_share(k,t,p+j,0);
            leak array_share(k,t,p+j,0);
            break;
        }
        open [_]array_share(k,t,p+j,n-j);
        j = j+1;
        recursive_call();
        close array_share(k,t,p+old_j,i+w-old_j);
        leak array_share(k,t,p+old_j,i+w-old_j);
    }
}
@*/
/*@
lem empty_cells<T>(k: lifetime_t,t: thread_id_t,p: *T)
    nonghost_callers_only
    req vf_core_deps::region(p,0) == true;
    ens full_borrow(k,vf_core_deps::cells(t,p,0)) &*& [_]vf_core_deps::live_alloc(k,p,0);
{
    close array(p,0,nil);
    close foreach(nil,own::<T>(t));
    close vf_core_deps::cells::<T>(t,p,0)();
    borrow(k,vf_core_deps::cells(t,p,0));
    leak borrow_end_token(k,vf_core_deps::cells(t,p,0));
    vf_core_deps::borrow_live_alloc(k,t,p,0);
}

lem select_chunk<T>(k: lifetime_t,t: thread_id_t,p: *T,l: usize,lo: usize,hi: usize,left: bool)
    nonghost_callers_only
    req full_borrow(k,vf_core_deps::cells(t,p,l)) &*& vf_core_deps::region(p,l) == true &*&
        [_]vf_core_deps::live_alloc(k,p,l) &*& 0 <= lo &*& lo <= hi &*& hi <= l;
    ens full_borrow(k,vf_core_deps::cells(t,p+lo,hi-lo)) &*& vf_core_deps::region(p+lo,hi-lo) == true &*&
        if left { full_borrow(k,vf_core_deps::cells(t,p,lo)) &*& vf_core_deps::region(p,lo) == true &*&
            [_]vf_core_deps::live_alloc(k,p,lo) }
        else { full_borrow(k,vf_core_deps::cells(t,p+hi,l-hi)) &*& vf_core_deps::region(p+hi,l-hi) == true &*&
            [_]vf_core_deps::live_alloc(k,p+hi,l-hi) };
{
    subregion(p,l,lo,hi-lo);
    split_cells(k,t,p,l,hi);
    split_cells(k,t,p,hi,lo);
    if left {
        live_subregion(k,p,l,0,lo);
        leak full_borrow(k,vf_core_deps::cells(t,p+hi,l-hi));
    } else {
        live_subregion(k,p,l,hi,l-hi);
        leak full_borrow(k,vf_core_deps::cells(t,p,lo));
    }
}
@*/
/*@
fix end_ptr<T>(p: *T, n: usize) -> *T {
    if std::mem::size_of::<T>() == 0 { n as *T } else { p+n }
}
pred cursor<T>(p: *T, e: *T, n: usize) =
    vf_core_deps::region(p,n) == true &*& e == end_ptr(p,n);

// The same word has two representations. Construct a transmute permission
// only in the non-ZST case, after establishing bounds at the end.
lem inspect<T>(p: *T,e: *T,n: usize)
    req cursor(p,e,n);
    ens cursor(p,e,n) &*& vf_core_deps::region(p,n) == true &*& e == end_ptr(p,n) &*&
        if std::mem::size_of::<T>() == 0 { e as usize == n } else {
            vf_core_deps::region(e,0) == true &*&
            vf_core_deps::intrinsics::cast_ok(e,vf_core_deps::ptr::NonNull::<T> { pointer: e }) &*&
            (e as usize-p as usize)/std::mem::size_of::<T>() == n &*& (p as usize == e as usize) == (n == 0)
        };
{
    open cursor(p,e,n);
    close cursor(p,e,n);
    if std::mem::size_of::<T>() != 0 {
        subregion(p,n,n,0);
        vf_core_deps::intrinsics::pointer_to_nonnull(e);
        mul_mono_l(0,n,std::mem::size_of::<T>());
        div_rem_nonneg_unique(e as usize-p as usize,std::mem::size_of::<T>(),n,0);
        if n > 0 { mul_mono_l(1,n,std::mem::size_of::<T>()); }
    }
}
@*/
/*@
pred window<T>(k: lifetime_t,t: thread_id_t,v: *[T]) =
    vf_core_deps::region(vf_core_deps::data(v),v.len()) == true &*&
    [_]vf_core_deps::live_alloc(k,vf_core_deps::data(v),v.len()) &*&
    full_borrow(k,vf_core_deps::cells(t,vf_core_deps::data(v),v.len()));

pred piece<T>(k: lifetime_t,t: thread_id_t,v: *[T],s: usize,r: bool,j: usize,x: *[T]) =
    vf_core_deps::data(x) == vf_core_deps::data(v)+chunk_start(v.len(),s,j,r) &*&
    x.len() == chunk_end(v.len(),s,j,r)-chunk_start(v.len(),s,j,r) &*&
    vf_core_deps::region(vf_core_deps::data(x),x.len()) == true &*&
    full_borrow(k,<[T]>.full_borrow_content(t,x));

pred step<T>(k: lifetime_t,t: thread_id_t,v: *[T],s: usize,r: bool,exact: bool,n: usize,back: bool,w: *[T],answer: vf_core_deps::Option<*mut [T]>) =
    window(k,t,w) &*& (!exact || w.len()%s == 0) &*&
    if n >= chunks(v.len(),s,exact) {
        answer == vf_core_deps::Option::None &*& w.len() == 0
    } else {
        answer == vf_core_deps::Option::Some(?x) &*&
        piece(k,t,v,s,r,if back { chunks(v.len(),s,exact)-1-n } else { n },x) &*&
        if r != back {
            vf_core_deps::data(w) == vf_core_deps::data(v) &*&
            w.len() == chunk_start(v.len(),s,if back { chunks(v.len(),s,exact)-1-n } else { n },r)
        } else {
            vf_core_deps::data(w) == vf_core_deps::data(v)+chunk_end(v.len(),s,if back { chunks(v.len(),s,exact)-1-n } else { n },r) &*&
            w.len() == v.len()-chunk_end(v.len(),s,if back { chunks(v.len(),s,exact)-1-n } else { n },r)
        }
    };

lem partition_step<T>(k: lifetime_t,t: thread_id_t,v: *[T],s: usize,r: bool,exact: bool,n: usize,back: bool,w: *[T],x: *[T],lo: usize,hi: usize)
    nonghost_callers_only
    req window(k,t,v) &*& 0 < s &*& (!exact || v.len()%s == 0) &*&
        0 <= n &*& n < chunks(v.len(),s,exact) &*&
        chunk_start(v.len(),s,if back { chunks(v.len(),s,exact)-1-n } else { n },r) == lo &*&
        chunk_end(v.len(),s,if back { chunks(v.len(),s,exact)-1-n } else { n },r) == hi &*&
        vf_core_deps::data(x) == vf_core_deps::data(v)+lo &*& x.len() == hi-lo &*&
        if r != back { vf_core_deps::data(w) == vf_core_deps::data(v) &*& w.len() == lo }
        else { vf_core_deps::data(w) == vf_core_deps::data(v)+hi &*& w.len() == v.len()-hi };
    ens step(k,t,v,s,r,exact,n,back,w,vf_core_deps::Option::Some(x));
{
    open window::<T>(k,t,v);
    let l = v.len();
    let j = if back { chunks(l,s,exact)-1-n } else { n };
    chunk_bounds(l,s,j,r,exact);
    select_chunk(k,t,vf_core_deps::data(v),l,lo,hi,r!=back);
    cells_to_slice(k,t,x);
    close piece::<T>(k,t,v,s,r,j,x);
    close window::<T>(k,t,w);
    if exact {
        chunk_counts(l,s);
        if back { div_rem_nonneg_unique(w.len(),s,j,0); }
        else { div_rem_nonneg_unique(w.len(),s,l/s-1-j,0); }
    }
    close step::<T>(k,t,v,s,r,exact,n,back,w,vf_core_deps::Option::Some(x));
}

lem finish_empty_step<T>(k: lifetime_t,t: thread_id_t,v: *[T],s: usize,r: bool,exact: bool,n: usize,back: bool,w: *[T])
    nonghost_callers_only
    req full_borrow(k,vf_core_deps::cells(t,vf_core_deps::data(v),v.len())) &*&
        vf_core_deps::region(vf_core_deps::data(w),0) == true &*& w.len() == 0 &*&
        0 < s &*& n >= chunks(v.len(),s,exact);
    ens step(k,t,v,s,r,exact,n,back,w,vf_core_deps::Option::None);
{
    leak full_borrow(k,vf_core_deps::cells(t,vf_core_deps::data(v),v.len()));
    empty_cells(k,t,vf_core_deps::data(w));
    close window::<T>(k,t,w);
    div_rem_nonneg(0,s);
    close step::<T>(k,t,v,s,r,exact,n,back,w,vf_core_deps::Option::None);
}
@*/

/*@
// A random access borrows just its own cells. In particular the two
// permissions remain linear when both logical intervals have zero bytes.
pred chunk_borrow<T>(k: lifetime_t, t: thread_id_t, v: *[T], s: usize, r: bool, i: usize) =
    full_borrow(k,vf_core_deps::cells(t,vf_core_deps::data(v)+chunk_start(v.len(),s,i,r),
        chunk_end(v.len(),s,i,r)-chunk_start(v.len(),s,i,r)));

lem chunk_pair_borrows<T>(k: lifetime_t, t: thread_id_t, v: *[T], s: usize,
                          r: bool, exact: bool, i: usize, j: usize)
    nonghost_callers_only
    req window(k,t,v) &*& 0 < s &*& 0 <= i &*& i < chunks(v.len(),s,exact) &*&
        0 <= j &*& j < chunks(v.len(),s,exact) &*& i != j;
    ens vf_core_deps::region(vf_core_deps::data(v),v.len()) == true &*&
        [_]vf_core_deps::live_alloc(k,vf_core_deps::data(v),v.len()) &*&
        chunk_borrow(k,t,v,s,r,i) &*& chunk_borrow(k,t,v,s,r,j);
{
    open window::<T>(k,t,v);
    let l = v.len();
    let p = vf_core_deps::data(v);
    chunk_pair(l,s,i,j,r,exact);
    chunk_bounds(l,s,i,r,exact);
    chunk_bounds(l,s,j,r,exact);
    let a = chunk_start(l,s,i,r);
    let b = chunk_end(l,s,i,r);
    let c = chunk_start(l,s,j,r);
    let d = chunk_end(l,s,j,r);
    if b <= c {
        select_chunk(k,t,p,l,c,d,true);
        select_chunk(k,t,p,c,a,b,true);
        leak full_borrow(k,vf_core_deps::cells(t,p,a));
    } else {
        select_chunk(k,t,p,l,a,b,true);
        select_chunk(k,t,p,a,c,d,true);
        leak full_borrow(k,vf_core_deps::cells(t,p,c));
    }
    close chunk_borrow::<T>(k,t,v,s,r,i);
    close chunk_borrow::<T>(k,t,v,s,r,j);
}

// Sequential iteration can pass the entire window. After a random access
// the caller can instead frame the outstanding item and supply only the
// borrow at q - 1. This never returns ownership of the outstanding item.
pred back_input<T>(k: lifetime_t, t: thread_id_t, v: *[T], s: usize, r: bool, exact: bool, whole: bool) =
    vf_core_deps::region(vf_core_deps::data(v),v.len()) == true &*&
    [_]vf_core_deps::live_alloc(k,vf_core_deps::data(v),v.len()) &*&
    if whole { full_borrow(k,vf_core_deps::cells(t,vf_core_deps::data(v),v.len())) }
    else { 0 < chunks(v.len(),s,exact) &*& chunk_borrow(k,t,v,s,r,chunks(v.len(),s,exact)-1) };

pred back_result<T>(k: lifetime_t, t: thread_id_t, v: *[T], s: usize, r: bool, exact: bool,
                    whole: bool, w: *[T], answer: vf_core_deps::Option<*mut [T]>) =
    if whole { step(k,t,v,s,r,exact,0,true,w,answer) }
    else {
        answer == vf_core_deps::Option::Some(?x) &*&
        piece(k,t,v,s,r,chunks(v.len(),s,exact)-1,x) &*&
        vf_core_deps::region(vf_core_deps::data(w),w.len()) == true &*&
        [_]vf_core_deps::live_alloc(k,vf_core_deps::data(w),w.len()) &*&
        w.len() == (chunks(v.len(),s,exact)-1)*s &*&
        chunks(w.len(),s,exact) == chunks(v.len(),s,exact)-1 &*&
        vf_core_deps::data(w) == vf_core_deps::data(v)+(if r { v.len()-w.len() } else { 0 })
    };

lem finish_back<T>(k: lifetime_t, t: thread_id_t, v: *[T], s: usize, r: bool, exact: bool,
                   whole: bool, w: *[T], x: *[T], lo: usize, hi: usize)
    nonghost_callers_only
    req back_input(k,t,v,s,r,exact,whole) &*& 0 < s &*& (!exact || v.len()%s == 0) &*&
        0 < chunks(v.len(),s,exact) &*& chunk_start(v.len(),s,chunks(v.len(),s,exact)-1,r) == lo &*&
        chunk_end(v.len(),s,chunks(v.len(),s,exact)-1,r) == hi &*&
        vf_core_deps::data(x) == vf_core_deps::data(v)+lo &*& x.len() == hi-lo &*&
        if r { vf_core_deps::data(w) == vf_core_deps::data(v)+hi &*& w.len() == v.len()-hi }
        else { vf_core_deps::data(w) == vf_core_deps::data(v) &*& w.len() == lo };
    ens back_result(k,t,v,s,r,exact,whole,w,vf_core_deps::Option::Some(x));
{
    open back_input::<T>(k,t,v,s,r,exact,whole);
    if whole {
        close window::<T>(k,t,v);
        partition_step(k,t,v,s,r,exact,0,true,w,x,lo,hi);
    } else {
        let p = vf_core_deps::data(v);
        let l = v.len();
        let i = chunks(l,s,exact)-1;
        chunk_bounds(l,s,i,r,exact);
        open chunk_borrow::<T>(k,t,v,s,r,i);
        subregion(p,l,lo,hi-lo);
        cells_to_slice(k,t,x);
        close piece::<T>(k,t,v,s,r,i,x);
        if r { live_subregion(k,p,l,hi,l-hi); }
        else { live_subregion(k,p,l,0,lo); }
        div_rem_nonneg_unique(w.len(),s,i,0);
    }
    close back_result::<T>(k,t,v,s,r,exact,whole,w,vf_core_deps::Option::Some(x));
}
@*/

mod cursors;
#[path = "chunks.rs"]
mod std;
