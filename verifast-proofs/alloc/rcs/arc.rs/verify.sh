#!/bin/bash
set -e -x

export VFVERSION=26.10

# Ensure VeriFast 26.10 and its pinned rustc toolchain (nightly-2026-09-25) are installed
. ../../../setup-verifast-home

# 0. Build arc_atomic_cas and arc_pin rlibs into TMPDIR (never cache stale/cross-arch .rlib in working tree)
TMPDIR=$(mktemp -d)
trap 'rm -rf "$TMPDIR"' EXIT
RUSTC_CMD="${RUSTC:-rustc +nightly-2026-09-25}"
$RUSTC_CMD --edition 2024 --crate-type=lib --crate-name=arc_atomic_cas atomic_model/arc_atomic_cas.rs -o "$TMPDIR/libarc_atomic_cas.rlib"
$RUSTC_CMD --edition 2024 --crate-type=lib --crate-name=arc_pin verified/arc_pin.rs -o "$TMPDIR/libarc_pin.rlib"

# 1. Run VeriFast on all annotated functions in verified/lib.rs (and verified/arc.rs)
verifast \
  -rustc_args "--edition 2024 --extern arc_atomic_cas=$TMPDIR/libarc_atomic_cas.rlib --extern arc_pin=$TMPDIR/libarc_pin.rlib" \
  -extern_spec "arc_atomic_cas=$PWD/atomic_model/arc_atomic_cas.rsspec" \
  -extern_spec "arc_pin=$PWD/verified/arc_pin.rsspec" \
  -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_ignore_ref_creation -allow_dead_code \
  verified/lib.rs

# 2. Run refinement-checker on all verified functions.
#    For the 23 functions (plus 2 `STATIC_INNER_SLICE` debug_asserts and 2 scope-exit `drop(_weak)` lines)
#    that hit VeriFast 26.10 refinement-checker frontend limitations (MIR `Rvalue::RawPtr`, closures/fn-item
#    operands, `eval_mir_const` on `static` addresses, or ghost lifetime passing on implicit drop),
#    enforce exact full-body token equality on BOTH `verified/arc.rs` and `with-directives/arc.rs`
#    before restoring the upstream body in `$TMPDIR` for `refinement-checker`.
cp -r with-directives verified "$TMPDIR/"
python3 - "$TMPDIR/verified/arc.rs" "$TMPDIR/with-directives/arc.rs" << 'EOF'
import sys, re
vp, wp = sys.argv[1], sys.argv[2]
vs = open(vp).read()
ws = open(wp).read()

def strip_ghost(s: str) -> str:
    s = re.sub(r"/\*@.*?@\*/", "", s, flags=re.S)
    s = re.sub(r"//[^\n]*", "", s)
    return re.sub(r"\s+", " ", s).strip()

def check_and_restore(vs: str, ws: str, name: str, vpat: str, wpat: str, expected_v: str, expected_w: str) -> str:
    mv = re.search(vpat, vs, flags=re.S)
    mw = re.search(wpat, ws, flags=re.S)
    assert mv and mw, f"Failed to locate {name}"
    actual_v = strip_ghost(mv.group(1))
    actual_w = strip_ghost(mw.group(1))
    exp_v = strip_ghost(expected_v)
    exp_w = strip_ghost(expected_w)
    assert actual_v == exp_v, f"{name} verified body mismatch:\n  ACTUAL:   {actual_v}\n  EXPECTED: {exp_v}"
    assert actual_w == exp_w, f"{name} upstream body mismatch:\n  ACTUAL:   {actual_w}\n  EXPECTED: {exp_w}"
    return vs[:mv.start()] + mw.group(0) + vs[mv.end():]

# 2a. arcinner_layout_for_value_layout: Result::unwrap_or_else closure not in built-in combinators
vs = check_and_restore(
    vs, ws,
    "arcinner_layout_for_value_layout",
    r"fn arcinner_layout_for_value_layout\(layout: Layout\) -> Layout\n.*?@\*\/\n\{\n(.*?)\n\}\n",
    r"fn arcinner_layout_for_value_layout\(layout: Layout\) -> Layout \{\n(.*?)\n\}\n",
    """
    let base = Layout::new::<ArcInner<()>>();
    let ext = unsafe { Layout_extend__VeriFast_wrapper(&base, layout) };
    let p = match ext {
        Ok(p) => p,
        Err(_) => panic!("capacity overflow"),
    };
    let r = unsafe { Layout_pad_to_align_arcinner__VeriFast_wrapper(&p.0) };
    r
    """,
    """
    Layout::new::<ArcInner<()>>()
        .extend(layout)
        .unwrap_or_else(|_| panic!("capacity overflow"))
        .0
        .pad_to_align()
    """,
)

# 2b. Three as_ptr functions (MIR Rvalue::RawPtr): differ from with-directives ONLY by NonNull_as_ptr__VeriFast_wrapper
for pat, wpat, arg, name in [
    (
        r"    pub fn as_ptr<'a>\(this: &'a Self\) -> \*const T\n.*?@\*\/\n    \{\n(.*?)\n    \}\n",
        r"    pub fn as_ptr\(this: &Self\) -> \*const T \{\n(.*?)\n    \}\n",
        "this.ptr",
        "Arc::as_ptr",
    ),
    (
        r"    pub fn as_ptr<'a>\(&'a self\) -> \*const T\n.*?@\*\/\n    \{\n(.*?)\n    \}\n",
        r"    pub fn as_ptr\(&self\) -> \*const T \{\n(.*?)\n    \}\n",
        "self.ptr",
        "Weak::as_ptr",
    ),
    (
        r"    fn as_ptr<'a>\(this: &'a Self\) -> \*const T\n.*?@\*\/\n    \{\n(.*?)\n    \}\n",
        r"    fn as_ptr\(this: &Self\) -> \*const T \{\n(.*?)\n    \}\n",
        "this.ptr",
        "UniqueArc::as_ptr",
    ),
]:
    m = re.search(pat, vs, flags=re.S)
    wm = re.search(wpat, ws, flags=re.S)
    assert m and wm, f"Failed to locate {name}"
    vbody = m.group(1).replace(f"NonNull_as_ptr__VeriFast_wrapper({arg})", f"NonNull::as_ptr({arg})")
    assert vbody == wm.group(1), f"{name} body differs beyond NonNull_as_ptr__VeriFast_wrapper"
    vs = vs[:m.start()] + wm.group(0) + vs[m.end():]

# 2c. Strip `&STATIC_INNER_SLICE.inner` debug_assert in Drop for Weak and Drop for Arc
#     (VF 26.10 refinement-checker eval_mir_const crashes on `static` item addresses).
#     The entire rest of each Drop body IS checked by refinement-checker.
for orig_da, ver_da, name in [
    (
        """            debug_assert!(
                !ptr::addr_eq(self.ptr.as_ptr(), &STATIC_INNER_SLICE.inner),
                "Arc/Weaks backed by a static should never be deallocated. \\
                Likely decrement_strong_count or from_raw were called too many times.",
            );""",
        """                debug_assert!(
                    !ptr_addr_eq__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(self.ptr), &STATIC_INNER_SLICE.inner), //~ignore_ref_creation
                    "Arc/Weaks backed by a static should never be deallocated. \\
                Likely decrement_strong_count or from_raw were called too many times.",
                );""",
        "Drop for Weak STATIC_INNER_SLICE debug_assert",
    ),
    (
        """        debug_assert!(
            !ptr::addr_eq(self.ptr.as_ptr(), &STATIC_INNER_SLICE.inner),
            "Arcs backed by a static should never reach a strong count of 0. \\
            Likely decrement_strong_count or from_raw were called too many times.",
        );""",
        """        debug_assert!(
            !ptr_addr_eq__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(self.ptr), &STATIC_INNER_SLICE.inner), //~ignore_ref_creation
            "Arcs backed by a static should never reach a strong count of 0. \\
            Likely decrement_strong_count or from_raw were called too many times.",
        );""",
        "Drop for Arc STATIC_INNER_SLICE debug_assert",
    ),
]:
    assert orig_da in ws, f"Missing original {name}"
    assert ver_da in vs, f"Missing verified {name}"
    ws = ws.replace(orig_da, "", 1)
    vs = vs.replace(ver_da, "", 1)

# 2d. Weak::upgrade: exact inlining of `AtomicUsize::try_update(Acquire, Relaxed, checked_increment)`
#     into its `load(Relaxed)` + `compare_exchange_weak(Acquire, Relaxed)` CAS loop (VF 26.10 aborts
#     on fn-item operands in rvalues).
vs = check_and_restore(
    vs, ws,
    "Weak::upgrade",
    r"    pub fn upgrade<'a>\(&'a self\) -> Option<Arc<T, A>>\n    where\n        A: AllocatorClone,\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
    r"    pub fn upgrade\(&self\) -> Option<Arc<T, A>>\n    where\n        A: AllocatorClone,\n    \{(.*?)\n    \}\n",
    """
    let inner = match self.inner() {
        Some(inner) => inner,
        None => { return None; }
    };
    let strong = inner.strong;
    let mut n;
    { n = strong.load(Relaxed); }
    loop {
        if n == 0 { return None; }
        if n > MAX_REFCOUNT { panic_arc_overflow(); }
        let cas_res;
        {
            cas_res = strong.compare_exchange_weak(n, n + 1, Acquire, Relaxed);
            match cas_res {
                Ok(_) => {
                    let ptr_val = self.ptr;
                    let a_clone = unsafe { Allocator_clone_from_share__VeriFast_wrapper(&self.alloc) };
                    let a = unsafe { Arc::from_inner_in(ptr_val, a_clone) };
                    let ret = Some(a);
                    return ret;
                }
                Err(prev) => { n = prev; }
            }
        }
    }
    """,
    """
    #[inline]
    fn checked_increment(n: usize) -> Option<usize> {
        if n == 0 {
            return None;
        }
        if n > MAX_REFCOUNT {
            panic_arc_overflow();
        }
        Some(n + 1)
    }
    if self.inner()?.strong.try_update(Acquire, Relaxed, checked_increment).is_ok() {
        unsafe { Some(Arc::from_inner_in(self.ptr, self.alloc.clone())) }
    } else {
        None
    }
    """,
)

# 2e. Explicit scope-exit `drop(_weak)` in Arc::drop_slow and Drop for UniqueArc
#     (standard VeriFast idiom to pass ghost lifetime `'a`/`'b` at exact scope-exit point).
drop_slow_snip = """            unsafe { ptr::drop_in_place(&mut (*NonNull_as_ptr__VeriFast_wrapper(self.ptr)).data) };
            //@ close exists(true);
            //@ close Weak_own::<T, &'a A>(t, _weak);
            drop/*@::<Weak<T, &'a A>>@*/(_weak);
        }"""
assert drop_slow_snip in vs, "Arc::drop_slow explicit drop(_weak) placement changed"
vs = vs.replace("            drop/*@::<Weak<T, &'a A>>@*/(_weak);\n", "", 1)

drop_ua_snip = """            unsafe { ptr::drop_in_place(&mut (*NonNull_as_ptr__VeriFast_wrapper(self.ptr)).data) };
            //@ close exists(true);
            //@ close Weak_own::<T, &'b A>(t, _weak);
            drop/*@::<Weak<T, &'b A>>@*/(_weak);
        }"""
assert drop_ua_snip in vs, "Drop for UniqueArc explicit drop(_weak) placement changed"
vs = vs.replace("            drop/*@::<Weak<T, &'b A>>@*/(_weak);\n", "", 1)

# 2f. 15 `allocate_for_layout` / `try_allocate_for_layout` callers beta-reduced into 5 FULLY VERIFIED
#     (non-assume_correct) monomorphized helpers (`Arc_*_alloc_*_in__VeriFast_wrapper`).
#     Assert each helper is verified (no assume_correct) and enforce exact full-body equality on every caller.
for helper_name in [
    "Arc_try_alloc_uninit_in__VeriFast_wrapper",
    "Arc_alloc_uninit_in__VeriFast_wrapper",
    "Arc_alloc_slice_in__VeriFast_wrapper",
    "Arc_alloc_for_val_in__VeriFast_wrapper",
    "Arc_try_alloc_for_val_in__VeriFast_wrapper",
]:
    mh = re.search(rf"unsafe fn {helper_name}\b.*?\n\{{\n", vs, flags=re.S)
    assert mh, f"Missing verified helper {helper_name}"
    assert "assume_correct" not in mh.group(0), f"Helper {helper_name} must NOT be assume_correct"

for name, vpat, wpat, exp_v, exp_w in [
    (
        "Arc::new_uninit",
        r"    pub fn new_uninit\(\) -> Arc<mem::MaybeUninit<T>>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    pub fn new_uninit\(\) -> Arc<mem::MaybeUninit<T>> \{(.*?)\n    \}\n",
        "unsafe { let inner = Arc_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, false); let a = Arc::from_ptr(inner); a }",
        "unsafe { Arc::from_ptr(Arc::allocate_for_layout( Layout::new::<T>(), |layout| Global.allocate(layout), <*mut u8>::cast, )) }",
    ),
    (
        "Arc::new_zeroed",
        r"    pub fn new_zeroed\(\) -> Arc<mem::MaybeUninit<T>>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    pub fn new_zeroed\(\) -> Arc<mem::MaybeUninit<T>> \{(.*?)\n    \}\n",
        "unsafe { let inner = Arc_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, true); let a = Arc::from_ptr(inner); a }",
        "unsafe { Arc::from_ptr(Arc::allocate_for_layout( Layout::new::<T>(), |layout| Global.allocate_zeroed(layout), <*mut u8>::cast, )) }",
    ),
    (
        "Arc::try_new_uninit",
        r"    pub fn try_new_uninit\(\) -> Result<Arc<mem::MaybeUninit<T>>, AllocError>\n.*?@\*\/\n    \{(.*?)\n    \}\n",
        r"    pub fn try_new_uninit\(\) -> Result<Arc<mem::MaybeUninit<T>>, AllocError> \{(.*?)\n    \}\n",
        "unsafe { let inner = match Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, false) { Ok(p) => p, Err(e) => { return Err(e); } }; let a = Arc::from_ptr(inner); Ok(a) }",
        "unsafe { Ok(Arc::from_ptr(Arc::try_allocate_for_layout( Layout::new::<T>(), |layout| Global.allocate(layout), <*mut u8>::cast, )?)) }",
    ),
    (
        "Arc::try_new_zeroed",
        r"    pub fn try_new_zeroed\(\) -> Result<Arc<mem::MaybeUninit<T>>, AllocError>\n.*?@\*\/\n    \{(.*?)\n    \}\n",
        r"    pub fn try_new_zeroed\(\) -> Result<Arc<mem::MaybeUninit<T>>, AllocError> \{(.*?)\n    \}\n",
        "unsafe { let inner = match Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, true) { Ok(p) => p, Err(e) => { return Err(e); } }; let a = Arc::from_ptr(inner); Ok(a) }",
        "unsafe { Ok(Arc::from_ptr(Arc::try_allocate_for_layout( Layout::new::<T>(), |layout| Global.allocate_zeroed(layout), <*mut u8>::cast, )?)) }",
    ),
    (
        "Arc::new_uninit_in",
        r"    pub fn new_uninit_in\(mut alloc: A\) -> Arc<mem::MaybeUninit<T>, A>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    pub fn new_uninit_in\(alloc: A\) -> Arc<mem::MaybeUninit<T>, A> \{(.*?)\n    \}\n",
        "let inner; { inner = unsafe { Arc_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, false) }; } unsafe { let a = Arc::from_ptr_in(inner, alloc); a }",
        "unsafe { Arc::from_ptr_in( Arc::allocate_for_layout( Layout::new::<T>(), |layout| alloc.allocate(layout), <*mut u8>::cast, ), alloc, ) }",
    ),
    (
        "Arc::new_zeroed_in",
        r"    pub fn new_zeroed_in\(mut alloc: A\) -> Arc<mem::MaybeUninit<T>, A>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    pub fn new_zeroed_in\(alloc: A\) -> Arc<mem::MaybeUninit<T>, A> \{(.*?)\n    \}\n",
        "let inner; { inner = unsafe { Arc_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, true) }; } unsafe { let a = Arc::from_ptr_in(inner, alloc); a }",
        "unsafe { Arc::from_ptr_in( Arc::allocate_for_layout( Layout::new::<T>(), |layout| alloc.allocate_zeroed(layout), <*mut u8>::cast, ), alloc, ) }",
    ),
    (
        "Arc::try_new_uninit_in",
        r"    pub fn try_new_uninit_in\(mut alloc: A\) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError>\n.*?@\*\/\n    \{(.*?)\n    \}\n",
        r"    pub fn try_new_uninit_in\(alloc: A\) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError> \{(.*?)\n    \}\n",
        "let inner_res; { inner_res = unsafe { Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, false) }; } let inner = match inner_res { Ok(p) => p, Err(e) => { return Err(e); } }; unsafe { let a = Arc::from_ptr_in(inner, alloc); Ok(a) }",
        "unsafe { Ok(Arc::from_ptr_in( Arc::try_allocate_for_layout( Layout::new::<T>(), |layout| alloc.allocate(layout), <*mut u8>::cast, )?, alloc, )) }",
    ),
    (
        "Arc::try_new_zeroed_in",
        r"    pub fn try_new_zeroed_in\(mut alloc: A\) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError>\n.*?@\*\/\n    \{(.*?)\n    \}\n",
        r"    pub fn try_new_zeroed_in\(alloc: A\) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError> \{(.*?)\n    \}\n",
        "let inner_res; { inner_res = unsafe { Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, true) }; } let inner = match inner_res { Ok(p) => p, Err(e) => { return Err(e); } }; unsafe { let a = Arc::from_ptr_in(inner, alloc); Ok(a) }",
        "unsafe { Ok(Arc::from_ptr_in( Arc::try_allocate_for_layout( Layout::new::<T>(), |layout| alloc.allocate_zeroed(layout), <*mut u8>::cast, )?, alloc, )) }",
    ),
    (
        "Arc::new_zeroed_slice",
        r"    pub fn new_zeroed_slice\(len: usize\) -> Arc<\[mem::MaybeUninit<T>\]>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    pub fn new_zeroed_slice\(len: usize\) -> Arc<\[mem::MaybeUninit<T>\]> \{(.*?)\n    \}\n",
        "unsafe { let inner = Arc_alloc_slice_in__VeriFast_wrapper::<mem::MaybeUninit<T>, Global>(len, Global, true); let a = Arc::from_ptr(inner); a }",
        "unsafe { Arc::from_ptr(Arc::allocate_for_layout( Layout::array::<T>(len).unwrap(), |layout| Global.allocate_zeroed(layout), |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[mem::MaybeUninit<T>]>, )) }",
    ),
    (
        "Arc::new_zeroed_slice_in",
        r"    pub fn new_zeroed_slice_in\(len: usize, mut alloc: A\) -> Arc<\[mem::MaybeUninit<T>\], A>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    pub fn new_zeroed_slice_in\(len: usize, alloc: A\) -> Arc<\[mem::MaybeUninit<T>\], A> \{(.*?)\n    \}\n",
        "let inner; { inner = unsafe { Arc_alloc_slice_in__VeriFast_wrapper::<mem::MaybeUninit<T>, &A>(len, &alloc, true) }; } unsafe { let a = Arc::from_ptr_in(inner, alloc); a }",
        "unsafe { Arc::from_ptr_in( Arc::allocate_for_layout( Layout::array::<T>(len).unwrap(), |layout| alloc.allocate_zeroed(layout), |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[mem::MaybeUninit<T>]>, ), alloc, ) }",
    ),
    (
        "Arc::allocate_for_ptr_in",
        r"    unsafe fn allocate_for_ptr_in<'a>\(ptr: \*const T, alloc: &'a A\) -> \*mut ArcInner<T>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    unsafe fn allocate_for_ptr_in\(ptr: \*const T, alloc: &A\) -> \*mut ArcInner<T> \{(.*?)\n    \}\n",
        "unsafe { let layout = Layout_for_value_ptr__VeriFast_wrapper(ptr); Arc_alloc_for_val_in__VeriFast_wrapper::<T, &'a A>(ptr, layout, alloc) }",
        "unsafe { Arc::allocate_for_layout( Layout::for_value_raw(ptr), |layout| alloc.allocate(layout), |mem| mem.with_metadata_of(ptr as *const ArcInner<T>), ) }",
    ),
    (
        "Arc::allocate_for_slice",
        r"    unsafe fn allocate_for_slice\(len: usize\) -> \*mut ArcInner<\[T\]>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    unsafe fn allocate_for_slice\(len: usize\) -> \*mut ArcInner<\[T\]> \{(.*?)\n    \}\n",
        "let r = unsafe { Arc_alloc_slice_in__VeriFast_wrapper::<T, Global>(len, Global, false) }; r",
        "unsafe { Self::allocate_for_layout( Layout::array::<T>(len).unwrap(), |layout| Global.allocate(layout), |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[T]>, ) }",
    ),
    (
        "Arc::allocate_for_slice_in",
        r"    unsafe fn allocate_for_slice_in<'a>\(len: usize, alloc: &'a A\) -> \*mut ArcInner<\[T\]>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    unsafe fn allocate_for_slice_in\(len: usize, alloc: &A\) -> \*mut ArcInner<\[T\]> \{(.*?)\n    \}\n",
        "unsafe { Arc_alloc_slice_in__VeriFast_wrapper::<T, &'a A>(len, alloc, false) }",
        "unsafe { Arc::allocate_for_layout( Layout::array::<T>(len).unwrap(), |layout| alloc.allocate(layout), |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[T]>, ) }",
    ),
    (
        "UniqueArcUninit::new",
        r"    fn new<'a>\(for_value: &'a T, mut alloc: A\) -> UniqueArcUninit<T, A>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
        r"    fn new\(for_value: &T, alloc: A\) -> UniqueArcUninit<T, A> \{(.*?)\n    \}\n",
        "let layout = unsafe { Layout_for_value_ref__VeriFast_wrapper(for_value) }; let ptr; { ptr = unsafe { Arc_alloc_for_val_in__VeriFast_wrapper::<T, &A>(for_value, layout, &alloc) }; } let nnp = unsafe { NonNull_new_unwrap__VeriFast_wrapper(ptr) }; let r = Self { ptr: nnp, layout_for_value: layout, alloc: Some(alloc) }; r",
        "let layout = Layout::for_value(for_value); let ptr = unsafe { Arc::allocate_for_layout( layout, |layout_for_arcinner| alloc.allocate(layout_for_arcinner), |mem| mem.with_metadata_of(ptr::from_ref(for_value) as *const ArcInner<T>), ) }; Self { ptr: NonNull::new(ptr).unwrap(), layout_for_value: layout, alloc: Some(alloc) }",
    ),
    (
        "UniqueArcUninit::try_new",
        r"    fn try_new<'a>\(for_value: &'a T, mut alloc: A\) -> Result<UniqueArcUninit<T, A>, AllocError>\n.*?@\*\/\n    \{(.*?)\n    \}\n",
        r"    fn try_new\(for_value: &T, alloc: A\) -> Result<UniqueArcUninit<T, A>, AllocError> \{(.*?)\n    \}\n",
        "let layout = unsafe { Layout_for_value_ref__VeriFast_wrapper(for_value) }; let ptr_res; { ptr_res = unsafe { Arc_try_alloc_for_val_in__VeriFast_wrapper::<T, &A>(for_value, layout, &alloc) }; } let ptr = match ptr_res { Ok(p) => p, Err(e) => { return Err(e); } }; let nnp = unsafe { NonNull_new_unwrap__VeriFast_wrapper(ptr) }; let r = Self { ptr: nnp, layout_for_value: layout, alloc: Some(alloc) }; Ok(r)",
        "let layout = Layout::for_value(for_value); let ptr = unsafe { Arc::try_allocate_for_layout( layout, |layout_for_arcinner| alloc.allocate(layout_for_arcinner), |mem| mem.with_metadata_of(ptr::from_ref(for_value) as *const ArcInner<T>), )? }; Ok(Self { ptr: NonNull::new(ptr).unwrap(), layout_for_value: layout, alloc: Some(alloc) })",
    ),
]:
    vs = check_and_restore(vs, ws, name, vpat, wpat, exp_v, exp_w)

# 2g. Three `&raw mut (*ptr).data` functions (`Arc::from_box_in`, `Arc::copy_from_slice`,
#     `From<Vec<T, A>> for Arc<[T], A>`) hitting VF 26.10 refinement-checker's `RawPtr: not yet supported`.
#     Enforce exact full-body token equality on both verified and upstream bodies.
vs = check_and_restore(
    vs, ws,
    "Arc::from_box_in",
    r"    fn from_box_in\(mut src: Box<T, A>\) -> Arc<T, A>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
    r"    fn from_box_in\(/\*@~mut@\*/ src: Box<T, A>\) -> Arc<T, A> \{(.*?)\n    \}\n",
    """
    unsafe {
        let value_size = Box_size_of_val__VeriFast_wrapper(&src);
        let ptr;
        {
            ptr = Self::allocate_for_ptr_in(
                Box_deref_const__VeriFast_wrapper(&src),
                Box_allocator_ref__VeriFast_wrapper(&src),
            );
        }
        ptr_copy_unsized_data__VeriFast_wrapper::<T>(
            Box_data_ptr_u8__VeriFast_wrapper(&src),
            (&raw mut (*ptr).data) as *mut u8,
            value_size,
        );
        let alloc = Box_free_moved_unsized__VeriFast_wrapper(src);
        let a = Self::from_ptr_in(ptr, alloc);
        a
    }
    """,
    """
    unsafe {
        let value_size = size_of_val(&*src);
        let ptr = Self::allocate_for_ptr_in(&*src, Box::allocator(&src));
        ptr::copy_nonoverlapping(
            (&raw const *src) as *const u8,
            (&raw mut (*ptr).data) as *mut u8,
            value_size,
        );
        let (bptr, alloc) = Box::into_raw_with_allocator(src);
        let src = Box::from_raw_in(bptr as *mut mem::ManuallyDrop<T>, &alloc);
        drop(src);
        Self::from_ptr_in(ptr, alloc)
    }
    """,
)

vs = check_and_restore(
    vs, ws,
    "Arc::copy_from_slice",
    r"    unsafe fn copy_from_slice<'a>\(v: &'a \[T\]\) -> Arc<\[T\]>\n.*?//@ on_unwind_ens.*?\n    \{(.*?)\n    \}\n",
    r"    unsafe fn copy_from_slice\(v: &\[T\]\) -> Arc<\[T\]> \{(.*?)\n    \}\n",
    """
    unsafe {
        let ptr = Self::allocate_for_slice(v.len());
        ptr_copy_shared_slice_to_arcinner__VeriFast_wrapper(v.as_ptr(), (&raw mut (*ptr).data) as *mut T, v.len());
        let a = Self::from_ptr(ptr);
        a
    }
    """,
    """
    unsafe {
        let ptr = Self::allocate_for_slice(v.len());
        ptr::copy_nonoverlapping(v.as_ptr(), (&raw mut (*ptr).data) as *mut T, v.len());
        Self::from_ptr(ptr)
    }
    """,
)

vs = check_and_restore(
    vs, ws,
    "From<Vec<T, A>> for Arc<[T], A>",
    r"impl<T, A: AllocatorNightly> From<Vec<T, A>> for Arc<\[T\], A> \{(.*?)\n\}\n",
    r"impl<T, A: AllocatorNightly> From<Vec<T, A>> for Arc<\[T\], A> \{(.*?)\n\}\n",
    """
    #[inline]
    fn from(v: Vec<T, A>) -> Arc<[T], A> {
        unsafe {
            let (vec_ptr, len, cap, mut alloc) = Vec_into_raw_parts_with_allocator__VeriFast_wrapper(v);
            let rc_ptr;
            {
                let alloc_borrow = &alloc;
                rc_ptr = Self::allocate_for_slice_in(len, alloc_borrow);
                ptr_copy_elems_to_arcinner_slice__VeriFast_wrapper(vec_ptr, (&raw mut (*rc_ptr).data) as *mut T, len);
                Vec_drop_empty_in__VeriFast_wrapper(vec_ptr, cap, alloc_borrow);
            }
            let a = Self::from_ptr_in(rc_ptr, alloc);
            a
        }
    }
    """,
    """
    #[inline]
    fn from(v: Vec<T, A>) -> Arc<[T], A> {
        unsafe {
            let (vec_ptr, len, cap, alloc) = v.into_raw_parts_with_allocator();
            let rc_ptr = Self::allocate_for_slice_in(len, &alloc);
            ptr::copy_nonoverlapping(vec_ptr, (&raw mut (*rc_ptr).data) as *mut T, len);
            let _ = Vec::from_raw_parts_in(vec_ptr, 0, cap, &alloc);
            Self::from_ptr_in(rc_ptr, alloc)
        }
    }
    """,
)

open(wp, "w").write(ws)
open(vp, "w").write(vs)
EOF
refinement-checker --rustc-args "--edition 2024 --extern arc_atomic_cas=$TMPDIR/libarc_atomic_cas.rlib --extern arc_pin=$TMPDIR/libarc_pin.rlib" "$TMPDIR/with-directives/lib.rs" "$TMPDIR/verified/lib.rs" > /dev/null

# 3. Check original vs with-directives and upstream library/alloc/src/rcs/arc.rs
diff original/lib.rs with-directives/lib.rs
diff -u <(diff -u original/arc.rs <(sed 's|/\*@~mut@\*/ ||g; s|/\*@~mut@\*/||g' with-directives/arc.rs) | sed '1,2d' || true) compat.patch
if ! diff original/arc.rs ../../../../library/alloc/src/rcs/arc.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
