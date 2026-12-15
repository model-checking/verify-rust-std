# Shared staging, proof checks and trust audit for the Vec Part 2 suite.
export LC_ALL=C
vf_version=26.10
nightly=nightly-2026-09-25
suite=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
alloc_src=$suite/../../../../library/alloc/src
stock_vf=${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-$vf_version

annotated_sources=(
    collections/vec_deque/mod.rs
    raw_vec/mod.rs
    vec/extract_if.rs
    vec/into_iter.rs
    vec/mod.rs
    vec/spec_extend.rs
    vec/spec_from_elem.rs
    vec/spec_from_iter.rs
    vec/spec_from_iter_nested.rs
)
directive_sources=(raw_vec/mod.rs vec/extract_if.rs vec/into_iter.rs vec/spec_extend.rs vec/spec_from_iter.rs)
passthrough_sources=(
    vec/drain.rs
    vec/spec_extend_with.rs
)

check_snapshots() {
    local file
    diff -u <(printf '%s\n' "${annotated_sources[@]}") \
        <(cd "$suite/original" && find . -type f -printf '%P\n' | sort)
    diff -u <(printf '%s\n' "${annotated_sources[@]}") \
        <(cd "$suite/verified" && find . -type f -printf '%P\n' | sort)
    diff -u <(printf '%s\n' "${directive_sources[@]}") \
        <(cd "$suite/with-directives" && find . -type f -printf '%P\n' | sort)
    for file in "${annotated_sources[@]}"; do
        diff -u "$alloc_src/$file" "$suite/original/$file"
    done
}

annotate_stock_method() {
    local file=$1 signature=$2
    cat > stock-spec
    awk -v signature="$signature" '
        $0 == signature " {" {
            count++; print signature
            while ((getline line < "stock-spec") > 0) print line
            match(signature, /^[[:space:]]*/); print substr(signature, 1, RLENGTH) "{"
            next
        }
        { print }
        END { if (count != 1) exit 1 }
    ' "$file" > annotated-stock
    mv annotated-stock "$file"
}

# The stock preprocessor treats a nested function's contract as statements
# in the outer function. Reading the original item in an include expression
# lets it parse the contract and preserves the Rust item's def path for native
# refinement. The initial and terminal braces enclose the include expression.
stage_reserve_helper() {
    local original=$1 destination=$2
    awk '
        BEGIN { print "{"; print "        #[cold]" }
        /^        unsafe fn do_reserve_and_handle<A: Allocator>\($/ {
            copying=1; count++
        }
        copying && /^        \) \{$/ {
            print "        )"
            while ((getline line < "reserve-contract") > 0) print line
            print "        {"
            next
        }
        copying { print }
        copying && /^        }$/ { copying=0 }
        END {
            if (count != 1 || copying) exit 1
            print "        unsafe { do_reserve_and_handle(self, len, additional, elem_layout); }"
            print "}"
        }
    ' "$original" > "$destination"
}

stage_vec() {
    local stock=$stock_vf/tests/rust/safe_abstraction/vec/original file stub
    [[ $(head -1 "$stock_vf/bin/VERSION") == "$vf_version" ]] || {
        printf 'Expected VeriFast %s at %s\n' "$vf_version" "$stock_vf" >&2
        return 1
    }
    check_snapshots
    tmp=$(mktemp -d)
    if [[ ${VF_KEEP_TMP:-0} == 1 ]]; then
        printf 'Staged crates and transcripts: %s\n' "$tmp"
    else
        trap 'rm -rf -- "$tmp"' EXIT
    fi
    cd "$tmp"
    cp -RL -- "$stock" original
    find original -type f -name '*.rs' -exec sed -i 's/CURRENT_RUSTC_VERSION/1.100.0/g' {} +
    for file in "${passthrough_sources[@]}"; do
        cp -- "$alloc_src/$file" "original/$file"
    done
    cp -R "$suite/original/." original/
    cp -R original with-directives
    cp -R "$suite/with-directives/." with-directives/
    cp -R with-directives verified
    cp -R "$suite/verified/." verified/
    # Global is a unit struct in the staged alloc crate. The stock trait
    # bridge can derive Allocator from this field-free ownership predicate.
    sed -i '/^pub struct Global;$/a\//@ pred <Global>.own(t, v) = true;' verified/alloc.rs
    cat > reserve-contract <<'SPEC'
        /*@
        req thread_token(currentThread) &*& elem_layout.size() % elem_layout.align() == 0 &*&
            *slf |-> ?before &*& RawVecInner(currentThread, before, elem_layout, ?id, ?p, ?cap) &*&
            array_at_lft_(id.lft, p, cap * elem_layout.size(), ?bytes) &*& cap < len + additional;
        @*/
        /*@
        ens thread_token(currentThread) &*& *slf |-> ?after &*&
            RawVecInner(currentThread, after, elem_layout, id, ?p1, ?cap1) &*&
            array_at_lft_(id.lft, p1, cap1 * elem_layout.size(), ?bytes1) &*&
            take(length(bytes), bytes1) == bytes &*& cap < cap1 &*& len + additional <= cap1;
        @*/
SPEC
    stage_reserve_helper original/raw_vec/mod.rs verified/raw_vec/reserve_and_handle.rs
    cat > alloc-intrinsics.rsspec <<'SPEC'
mod num {
    impl usize {
        unsafe fn unchecked_sub(self: usize, rhs: usize) -> usize;
        //@ req rhs <= self;
        //@ ens result == self - rhs;
        //@ on_unwind_ens false;
    }
    impl std::cmp::Ord for usize {
        fn min(self: usize, other: usize) -> usize;
        //@ req true;
        //@ ens result == if self <= other { self } else { other };
        //@ on_unwind_ens false;
    }
}

/*@
pred_ctor slice_full_borrow_content_at_lft<T>(k0: lifetime_t, t: thread_id_t, l: *[T])() =
    array_at_lft::<T>(k0, strip_pointer_metadata(l as pointer) as *T, l.len(), ?elems) &*&
    foreach(elems, own::<T>(t));

lem full_borrow_slice_at_lft_to_full_borrow<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, l: *[T]);
    req full_borrow(k, slice_full_borrow_content_at_lft(k0, t, l)) &*& lifetime_inclusion(k, k0) == true;
    ens full_borrow(k, <[T]>.full_borrow_content(t, l));

fix ch24_decode_i8(byte: u8) -> i8 {
    if byte <= 127 { byte as i8 } else { (byte - 256) as i8 }
}

lem ch24_initialized_i8_bytes(bytes: list<u8>);
    req 0 <= length(bytes) &*& length(bytes) <= isize::MAX;
    ens std::mem::size_of::<i8>() == 1 &*& std::mem::align_of::<i8>() == 1 &*&
        vals__of_u8s_::<i8>(map(some, bytes), length(bytes)) ==
        map(some, map(ch24_decode_i8, bytes));

lem ch24_initialized_unit_bytes(count: usize);
    req 0 <= count &*& count <= usize::MAX;
    ens std::mem::size_of::<()>() == 0 &*& vals__of_u8s_::<()>([], count) ==
        map(some, repeat(nat_of_int(count), std_tuple_0_ {}));

pred ch24_trivial_clone_slice<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize);

lem ch24_close_mut_ref_tuple<'a, T>(t: thread_id_t, args: (&'a mut T,));
    req <&'a mut T>.own(t, args.0);
    ens <(&'a mut T,)>.own(t, args);
@*/
SPEC
    annotate_stock_method verified/collections/mod.rs '    pub const fn kind(&self) -> TryReserveErrorKind' <<'SPEC'
    /*@
    req thread_token(currentThread) &*& exists(?snapshot) &*& if snapshot {
        [?f](*self |-> ?e) &*& <TryReserveError>.own(currentThread, e) &*&
        ens [f](*self |-> e) &*& <TryReserveError>.own(currentThread, e) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    } else {
        [?q]lifetime_token(?k) &*& [_]TryReserveError_share(k, currentThread, self) &*& ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    };
    @*/
    //@ ens true;
    /*@ safety_proof { close exists(false); call(); } @*/
    //@ assume_correct
SPEC
    annotate_stock_method verified/alloc.rs 'pub const fn handle_alloc_error(layout: Layout) -> !' <<'SPEC'
//@ req <std::alloc::Layout>.own(currentThread, layout);
//@ ens false;
//@ assume_correct
SPEC
    stub=$(rustc +"$nightly" --crate-type proc-macro --crate-name safety --print file-names "$suite/safety_stub.rs")
    rustc +"$nightly" --crate-type proc-macro --crate-name safety "$suite/safety_stub.rs" --out-dir .
    rustc_args=(--edition=2024 --crate-name=alloc "--extern=safety=$stub" -Cpanic=abort -Awarnings
                '-Zcrate-attr=feature(register_tool)' '-Zcrate-attr=register_tool(lint)')
}

run_vf_tree() {
    local tree=$1
    shift
    # VeriFast appends its ghost command declarations after the include expression.
    "$stock_vf/bin/verifast" -skip_specless_fns -ignore_unwind_paths -allow_dead_code -allow_assume \
        -extern_spec std=alloc-intrinsics.rsspec -verbose 1 \
        -rustc_args "${rustc_args[*]} -Aincomplete_include" "$@" "$tree/lib.rs"
}

run_vf() {
    run_vf_tree verified "$@"
}

stage_smoke() {
    cp -R verified smoke-verified
    # Trait specialization resolves calls in the defining module.
    awk '
        BEGIN {
            into_iter="smoke-verified/vec/into_iter.rs"
            extract_if="smoke-verified/vec/extract_if.rs"
            print "" >> into_iter
            print "" >> extract_if
        }
        $0 == "// Begin vec::extract_if client" { extracting=1; starts++; next }
        $0 == "// End vec::extract_if client" { extracting=0; ends++; next }
        extracting { print >> extract_if; next }
        { print >> into_iter }
        END { if (starts != 1 || ends != 1 || extracting) exit 1 }
    ' "$suite/smoke.rs"
    cat >> smoke-verified/vec/mod.rs <<'RUST'

fn smoke_into_iter<Element, All: Allocator>(v: Vec<Element, All>) -> IntoIter<Element, All>
//@ req thread_token(currentThread) &*& Vec_own::<Element, All>(currentThread, v);
/*@
ens thread_token(currentThread) &*& vec::into_iter::iter_contents(currentThread, result, ?id, 0, ?values) &*&
    length(values) == v.len &*& result.cap == logical_cap(v);
@*/
/*@ safety_proof { let r = call(); close vec::into_iter::IntoIter_own::<Element, All>(_t, r); } @*/
{
    <Vec<Element, All> as IntoIterator>::into_iter(v)
}
RUST
    # The stock specializer looks up a method in its defining module.
    cat >> smoke-verified/vec/spec_from_iter_nested.rs <<'RUST'

pub(super) fn collect_default<Item, I>(iterator: I) -> Vec<Item>
where
    I: Iterator<Item = Item>,
//@ req thread_token(currentThread) &*& <I>.own(currentThread, iterator);
//@ ens thread_token(currentThread) &*& vec::Vec_own::<Item, alloc::Global>(currentThread, result);
{
    <Vec<Item> as SpecFromIterNested<Item, I>>::from_iter(iterator)
}
RUST
}

run_refinement() {
    "$stock_vf/bin/refinement-checker" --verbose 1 --rustc-args "${rustc_args[*]}" "$@"
}

diagnostic() {
    grep -m1 -E '(: error:|^error|^ERROR:|^Fatal error|: dead code)' "$1" || tail -1 "$1"
}

require_rust_body() {
    local vf_log=$1 native_log=$2 body=$3 native=${4:-$3}
    if ! grep -Fq -- "Verifying function '$body'" "$vf_log"; then
        printf 'Missing VeriFast check for %s\n' "$body" >&2
        return 1
    fi
    if ! grep -Fxq -e "Checking function body $native" \
                   -e "Function bodies for $native are identical" "$native_log" &&
        ! grep -Fq "Entering inlined call of $native with genv=" "$native_log"; then
        printf 'Missing native check for %s\n' "$native" >&2
        return 1
    fi
    printf 'PASS  body %s\n' "$body"
}

audit_into_iter_bridge() {
    local status=0
    diff -u --label original/raw_vec/mod.rs --label with-directives/raw_vec/mod.rs \
        original/raw_vec/mod.rs with-directives/raw_vec/mod.rs > raw-bridge.actual || status=$?
    [[ $status == 1 ]] || { printf 'Expected the audited RawVec bridge diff\n' >&2; return 1; }
    diff -u - raw-bridge.actual <<'BRIDGE' || return 1
--- original/raw_vec/mod.rs
+++ with-directives/raw_vec/mod.rs
@@ -245,14 +245,14 @@
     ///
     /// Note, that the requested capacity and `self.capacity()` could differ, as
     /// an allocator could overallocate and return a greater memory block than requested.
-    pub(crate) unsafe fn into_box(self, len: usize) -> Box<[MaybeUninit<T>], A> {
+    pub(crate) unsafe fn into_box(/*@~mut@*/ self, len: usize) -> Box<[MaybeUninit<T>], A> {
         // Sanity-check one half of the safety requirement (we cannot check the other half).
         debug_assert!(
             len <= self.capacity(),
             "`len` must be smaller than or equal to `self.capacity()`"
         );
 
-        let me = ManuallyDrop::new(self);
+        let /*@~mut@*/ me = ManuallyDrop::new(self);
         let slice = me.ptr().cast::<MaybeUninit<T>>().cast_slice(len);
         // SAFETY: `slice` is a valid pointer for `len` `T`s, and the
         // above `ManuallyDrop` ensures that the destructor of `me` which
@@ -451,8 +451,7 @@
     #[inline]
     fn with_capacity_in(capacity: usize, alloc: A, elem_layout: Layout) -> Self {
         match Self::try_allocate_in(capacity, AllocInit::Uninitialized, alloc, elem_layout) {
-            Ok(this) => {
-                // SAFETY: We already allocated at least `capacity`.
+            Ok(/*@~mut@*/ this) => {
                 unsafe {
                     // Make it more obvious that a subsequent Vec::reserve(capacity) will not allocate.
                     hint::assert_unchecked(!this.needs_to_grow(0, capacity, elem_layout));
@@ -466,7 +465,7 @@
     fn try_allocate_in(
         capacity: usize,
         init: AllocInit,
-        alloc: A,
+        /*@~mut@*/ alloc: A,
         elem_layout: Layout,
     ) -> Result<Self, TryReserveError> {
         // We avoid `unwrap_or_else` here because it bloats the amount of
@@ -627,7 +626,7 @@
 
     #[inline]
     const fn ptr<T>(&self) -> *mut T {
-        self.non_null::<T>().as_ptr()
+        self.ptr.as_ptr() as *mut T
     }
 
     #[inline]
BRIDGE
    status=0
    diff -u --label original/vec/extract_if.rs --label with-directives/vec/extract_if.rs \
        original/vec/extract_if.rs with-directives/vec/extract_if.rs > extract-bridge.actual || status=$?
    [[ $status == 1 ]] || { printf 'Expected the audited ExtractIf bridge diff\n' >&2; return 1; }
    diff -u - extract-bridge.actual <<'BRIDGE' || return 1
--- original/vec/extract_if.rs
+++ with-directives/vec/extract_if.rs
@@ -35,8 +35,15 @@
     old_len: usize,
     /// The filter test predicate.
     pred: F,
+    _thread_traits: core::marker::PhantomData<*const ()>,
 }
 
+// Make the bounds of the derived thread traits explicit to VeriFast.
+#[stable(feature = "extract_if", since = "1.87.0")]
+unsafe impl<'a, T: Send, F: Send, A: Allocator + Send> Send for ExtractIf<'a, T, F, A> {}
+#[stable(feature = "extract_if", since = "1.87.0")]
+unsafe impl<'a, T: Sync, F: Sync, A: Allocator + Sync> Sync for ExtractIf<'a, T, F, A> {}
+
 impl<'a, T, F, A: Allocator> ExtractIf<'a, T, F, A> {
     pub(super) fn new<R: RangeBounds<usize>>(vec: &'a mut Vec<T, A>, pred: F, range: R) -> Self {
         let old_len = vec.len();
@@ -47,7 +54,7 @@
         unsafe {
             vec.set_len(0);
         }
-        ExtractIf { vec, idx: start, del: 0, end, old_len, pred }
+        ExtractIf { vec, idx: start, del: 0, end, old_len, pred, _thread_traits: core::marker::PhantomData }
     }
 
     /// Returns a reference to the underlying allocator.
@@ -58,14 +65,22 @@
     }
 }
 
+unsafe fn call_extract_pred__VeriFast_wrapper<'slot, 'filter, T, F: FnMut(&'slot mut T) -> bool>(
+    filter: &'filter mut F,
+    element: &'slot mut T,
+) -> bool {
+    let args = (element,);
+    <F as FnMut<(&'slot mut T,)>>::call_mut(filter, args)
+}
+
 #[stable(feature = "extract_if", since = "1.87.0")]
-impl<T, F, A: Allocator> Iterator for ExtractIf<'_, T, F, A>
+impl<'a, T, F, A: Allocator> Iterator for ExtractIf<'a, T, F, A>
 where
     F: FnMut(&mut T) -> bool,
 {
     type Item = T;
 
-    fn next(&mut self) -> Option<T> {
+    fn next<'s>(&'s mut self) -> Option<T> {
         while self.idx < self.end {
             let i = self.idx;
             // SAFETY:
@@ -78,7 +93,10 @@
             //  Note: we can't use `vec.get_unchecked_mut(i)` here since the precondition for that
             //  function is that i < vec.len(), but we've set vec's length to zero.
             let cur = unsafe { &mut *self.vec.as_mut_ptr().add(i) };
-            let drained = (self.pred)(cur);
+            let drained;
+            {
+                drained = unsafe { call_extract_pred__VeriFast_wrapper(&mut self.pred, cur) };
+            }
             // Update the index *after* the predicate is called. If the index
             // is updated prior and the predicate panics, the element at this
             // index would be leaked.
@@ -86,7 +104,8 @@
             if drained {
                 self.del += 1;
                 // SAFETY: We never touch this element again after returning it.
-                return Some(unsafe { ptr::read(cur) });
+                let item = unsafe { ptr::read(cur) };
+                return Some(item);
             } else if self.del > 0 {
                 // SAFETY: `self.del` > 0, so the hole slot must not overlap with current element.
                 // We use copy for move, and never touch this element again.
@@ -105,7 +124,7 @@
 }
 
 #[stable(feature = "extract_if", since = "1.87.0")]
-impl<T, F, A: Allocator> Drop for ExtractIf<'_, T, F, A> {
+impl<'a, T, F, A: Allocator> Drop for ExtractIf<'a, T, F, A> {
     fn drop(&mut self) {
         if self.del > 0 {
             // SAFETY: Trailing unchecked items must be valid since we never touch them.
BRIDGE
    status=0
    diff -u --label original/vec/into_iter.rs --label with-directives/vec/into_iter.rs \
        original/vec/into_iter.rs with-directives/vec/into_iter.rs > bridge.actual || status=$?
    [[ $status == 1 ]] || { printf 'Expected the audited IntoIter bridge diff\n' >&2; return 1; }
    diff -u - bridge.actual <<'BRIDGE'
--- original/vec/into_iter.rs
+++ with-directives/vec/into_iter.rs
@@ -280,7 +280,7 @@
             self.end = self.end.wrapping_byte_sub(1);
             self.ptr
         } else {
-            if self.ptr == non_null!(self.end, T) {
+            if self.ptr.as_ptr() == self.end.cast_mut() {
                 return None;
             }
             let old = self.ptr;
@@ -298,7 +298,7 @@
             self.end.addr().wrapping_sub(self.ptr.as_ptr().addr())
         } else {
             // ignore-tidy-undocumented-unsafe
-            unsafe { non_null!(self.end, T).offset_from_unsigned(self.ptr) }
+            unsafe { self.end.offset_from_unsigned(self.ptr.as_ptr()) }
         };
         (exact, Some(exact))
     }
@@ -371,7 +371,7 @@
     #[inline]
     fn fold<B, F>(mut self, mut accum: B, mut f: F) -> B
     where
-        F: FnMut(B, Self::Item) -> B,
+        F: FnMut(B, T) -> B,
     {
         if T::IS_ZST {
             #[cfg_attr(
@@ -397,7 +397,7 @@
                     on_entry((self.buf, self.ptr, self.end, self.cap)),
                 ))
             )]
-            while self.ptr != non_null!(self.end, T) {
+            while self.ptr.as_ptr() != self.end.cast_mut() {
                 // SAFETY: we just checked that `self.ptr` is in bounds.
                 let tmp = unsafe { self.ptr.read() };
                 // SAFETY: the maximum this can be is `self.end`.
@@ -460,7 +460,7 @@
 
     #[requires(i < self.len())]
     #[cfg_attr(kani, kani::modifies(self))]
-    unsafe fn __iterator_get_unchecked(&mut self, i: usize) -> Self::Item
+    unsafe fn __iterator_get_unchecked(&mut self, i: usize) -> T
     where
         Self: TrustedRandomAccessNoCoerce,
     {
@@ -492,7 +492,7 @@
             // ignore-tidy-undocumented-unsafe
             Some(unsafe { ptr::read(self.ptr.as_ptr()) })
         } else {
-            if self.ptr == non_null!(self.end, T) {
+            if self.ptr.as_ptr() == self.end.cast_mut() {
                 return None;
             }
             // ignore-tidy-undocumented-unsafe
@@ -636,27 +636,32 @@
     }
 }
 
-#[stable(feature = "rust1", since = "1.0.0")]
-unsafe impl<#[may_dangle] T, A: Allocator> Drop for IntoIter<T, A> {
-    fn drop(&mut self) {
-        struct DropGuard<'a, T, A: Allocator>(&'a mut IntoIter<T, A>);
+struct IntoIterDropGuard<'a, T, A: Allocator>(*mut IntoIter<T, A>, PhantomData<&'a ()>);
 
-        impl<T, A: Allocator> Drop for DropGuard<'_, T, A> {
-            fn drop(&mut self) {
-                // ignore-tidy-undocumented-unsafe
-                unsafe {
-                    self.0.dealloc_only();
-                }
-            }
-        }
-
-        let guard = DropGuard(self);
-        // destroy the remaining elements
+impl<'a, T, A: Allocator> Drop for IntoIterDropGuard<'a, T, A> {
+    fn drop(&mut self) {
         // ignore-tidy-undocumented-unsafe
         unsafe {
-            ptr::drop_in_place(guard.0.as_raw_mut_slice());
+            (*self.0).dealloc_only();
         }
-        // now `guard` will be dropped and do the rest
+    }
+}
+
+unsafe fn drop_with_guard<'a, T, A: Allocator>(this: *mut IntoIter<T, A>) {
+    let guard: IntoIterDropGuard<'a, T, A> = IntoIterDropGuard(this, PhantomData);
+    // destroy the remaining elements
+    // ignore-tidy-undocumented-unsafe
+    unsafe {
+        let remaining = (*guard.0).as_raw_mut_slice();
+        ptr::drop_in_place(remaining);
+    }
+    // now `guard` will be dropped and do the rest
+}
+
+#[stable(feature = "rust1", since = "1.0.0")]
+unsafe impl<#[may_dangle] T, A: Allocator> Drop for IntoIter<T, A> {
+    fn drop(&mut self) {
+        unsafe { drop_with_guard(self) };
     }
 }
 
BRIDGE
    status=0
    diff -u --label original/vec/spec_extend.rs --label with-directives/vec/spec_extend.rs \
        original/vec/spec_extend.rs with-directives/vec/spec_extend.rs > extend-bridge.actual || status=$?
    [[ $status == 1 ]] || { printf 'Expected the audited SpecExtend bridge diff\n' >&2; return 1; }
    diff -u - extend-bridge.actual <<'BRIDGE' || return 1
--- original/vec/spec_extend.rs
+++ with-directives/vec/spec_extend.rs
@@ -30,14 +30,28 @@
 
 impl<T, A1: Allocator, A2: Allocator> SpecExtend<T, IntoIter<T, A2>> for Vec<T, A1> {
     fn spec_extend(&mut self, iterator: IntoIter<T, A2>) {
-        // ignore-tidy-undocumented-unsafe
-        unsafe {
-            self.append_elements(iterator.as_slice() as _);
-        }
-        iterator.forget_remaining_elements_and_dealloc();
+        unsafe { append_into_iter__VeriFast_wrapper(self, iterator) }
     }
 }
 
+pub(super) unsafe fn append_into_iter__VeriFast_wrapper<T, A1: Allocator, A2: Allocator>(
+    target: &mut Vec<T, A1>,
+    iterator: IntoIter<T, A2>,
+) {
+    let mut input = iterator;
+    // ignore-tidy-undocumented-unsafe
+    unsafe {
+        target.append_elements({
+            let slice;
+            {
+                slice = input.as_slice() as *const [T];
+            }
+            slice
+        });
+    }
+    input.forget_remaining_elements_and_dealloc();
+}
+
 impl<'a, T: 'a, I, A: Allocator> SpecExtend<&'a T, I> for Vec<T, A>
 where
     I: Iterator<Item = &'a T>,
@@ -53,12 +67,23 @@
     T: TrivialClone,
 {
     fn spec_extend(&mut self, iterator: slice::Iter<'a, T>) {
-        let slice = iterator.as_slice();
-        // ignore-tidy-undocumented-unsafe
-        unsafe { self.append_elements(slice) };
+        let slice = trivial_clone_source__VeriFast_wrapper(iterator);
+        unsafe { append_shared_slice__VeriFast_wrapper(self, slice) }
     }
 }
 
+pub(super) unsafe fn append_shared_slice__VeriFast_wrapper<'a, T, A: Allocator>(
+    target: &mut Vec<T, A>,
+    slice: &'a [T],
+) {
+    // ignore-tidy-undocumented-unsafe
+    unsafe { target.append_elements(slice) };
+}
+
+pub(super) fn trivial_clone_source__VeriFast_wrapper<'a, T: TrivialClone>(iterator: slice::Iter<'a, T>) -> &'a [T] {
+    iterator.as_slice()
+}
+
 #[cfg(kani)]
 mod verify {
     use core::kani;
BRIDGE
    status=0
    diff -u --label original/vec/spec_from_iter.rs --label with-directives/vec/spec_from_iter.rs \
        original/vec/spec_from_iter.rs with-directives/vec/spec_from_iter.rs > collect-bridge.actual || status=$?
    [[ $status == 1 ]] || { printf 'Expected the audited SpecFromIter bridge diff\n' >&2; return 1; }
    diff -u - collect-bridge.actual <<'BRIDGE'
--- original/vec/spec_from_iter.rs
+++ with-directives/vec/spec_from_iter.rs
@@ -44,22 +44,33 @@
         // than creating it through the generic FromIterator implementation would. That limitation
         // is not strictly necessary as Vec's allocation behavior is intentionally unspecified.
         // But it is a conservative choice.
-        let has_advanced = iterator.buf != iterator.ptr;
-        if !has_advanced || iterator.len() >= iterator.cap / 2 {
-            let it = ManuallyDrop::new(iterator);
+        let mut input = iterator;
+        let has_advanced = input.buf.as_ptr() != input.ptr.as_ptr();
+        if !has_advanced || {
+            let remaining = input.len();
+            let allocated = input.cap;
+            remaining >= allocated / 2
+        } {
+            let mut it = ManuallyDrop::new(input);
             // ignore-tidy-undocumented-unsafe
             unsafe {
                 if has_advanced {
-                    ptr::copy(it.ptr.as_ptr(), it.buf.as_ptr(), it.len());
+                    let src = it.ptr.as_ptr();
+                    let dst = it.buf.as_ptr();
+                    let n = it.len();
+                    ptr::copy(src, dst, n);
                 }
-                return Vec::from_parts(it.buf, it.len(), it.cap);
+                let buf = it.buf;
+                let len = it.len();
+                let capacity = it.cap;
+                return Vec::from_parts(buf, len, capacity);
             }
         }
 
         let mut vec = Vec::new();
         // must delegate to spec_extend() since extend() itself delegates
         // to spec_from for empty Vecs
-        vec.spec_extend(iterator);
+        unsafe { super::spec_extend::append_into_iter__VeriFast_wrapper(&mut vec, input) };
         vec
     }
 }
BRIDGE
}

collect_assumptions() {
    local tree=$1
    find "$tree" -type f -name '*.rs' -exec awk -v root="$tree/" '
        FNR==1 { fn="" }
        /^[[:space:]]*\/\// && !/^[[:space:]]*\/\/@/ { next }
        match($0, /(^|[[:space:]])(lem|fn)[[:space:]]+[[:alnum:]_]+(::[[:alnum:]_]+)*/) {
            fn=substr($0,RSTART,RLENGTH); sub(/^.*(lem|fn)[[:space:]]+/,"",fn)
        }
        /(^|[^[:alnum:]_:])assume([^[:alnum:]_]|$)/ {
            line=$0
            sub(/^[[:space:]]*(\/\/@[[:space:]]*)?/,"",line)
            print substr(FILENAME,length(root)+1) "|" fn "|" line
        }
    ' {} + | sort
}

collect_qualified_assumptions() {
    local tree=$1
    find "$tree" -type f -name '*.rs' -exec awk -v root="$tree/" '
        FNR==1 { if (active) exit 1 }
        {
            if (!active) {
                if (!match($0,/::[[:space:]]*assume([^[:alnum:]_]|$)/)) next
                line=substr($0,RSTART)
                active=1; opened=0; depth=0
            } else {
                line=$0
            }
            print substr(FILENAME,length(root)+1) "|" FNR "|" $0
            for (i=1; i<=length(line); i++) {
                ch=substr(line,i,1)
                if (ch=="(") { opened=1; depth++ }
                if (ch==")" && opened && --depth==0) { active=0; break }
            }
        }
        END { if (active) exit 1 }
    ' {} + | sort -t'|' -k1,1 -k2,2n | cut -d'|' -f1,3-
}

audit_assumptions() {
    local tree
    diff -u - alloc-intrinsics.rsspec <<'SPEC' || return 1
mod num {
    impl usize {
        unsafe fn unchecked_sub(self: usize, rhs: usize) -> usize;
        //@ req rhs <= self;
        //@ ens result == self - rhs;
        //@ on_unwind_ens false;
    }
    impl std::cmp::Ord for usize {
        fn min(self: usize, other: usize) -> usize;
        //@ req true;
        //@ ens result == if self <= other { self } else { other };
        //@ on_unwind_ens false;
    }
}

/*@
pred_ctor slice_full_borrow_content_at_lft<T>(k0: lifetime_t, t: thread_id_t, l: *[T])() =
    array_at_lft::<T>(k0, strip_pointer_metadata(l as pointer) as *T, l.len(), ?elems) &*&
    foreach(elems, own::<T>(t));

lem full_borrow_slice_at_lft_to_full_borrow<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, l: *[T]);
    req full_borrow(k, slice_full_borrow_content_at_lft(k0, t, l)) &*& lifetime_inclusion(k, k0) == true;
    ens full_borrow(k, <[T]>.full_borrow_content(t, l));

fix ch24_decode_i8(byte: u8) -> i8 {
    if byte <= 127 { byte as i8 } else { (byte - 256) as i8 }
}

lem ch24_initialized_i8_bytes(bytes: list<u8>);
    req 0 <= length(bytes) &*& length(bytes) <= isize::MAX;
    ens std::mem::size_of::<i8>() == 1 &*& std::mem::align_of::<i8>() == 1 &*&
        vals__of_u8s_::<i8>(map(some, bytes), length(bytes)) ==
        map(some, map(ch24_decode_i8, bytes));

lem ch24_initialized_unit_bytes(count: usize);
    req 0 <= count &*& count <= usize::MAX;
    ens std::mem::size_of::<()>() == 0 &*& vals__of_u8s_::<()>([], count) ==
        map(some, repeat(nat_of_int(count), std_tuple_0_ {}));

pred ch24_trivial_clone_slice<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize);

lem ch24_close_mut_ref_tuple<'a, T>(t: thread_id_t, args: (&'a mut T,));
    req <&'a mut T>.own(t, args.0);
    ens <(&'a mut T,)>.own(t, args);
@*/
SPEC
    for tree in original with-directives verified; do
        find "$tree" -type f -name '*.rs' -exec awk '
            FNR==1 { carry="" }
            {
                line=$0
                sub(/^[[:space:]]*\/\/@[[:space:]]*/,"",line)
                line=carry " " line
                if (line ~ /(^|[^[:alnum:]_])assume[[:space:]]*\([[:space:]]*false([^[:alnum:]_]|$)/) {
                    print FILENAME ":" FNR ": forbidden false assumption" > "/dev/stderr"
                    bad=1
                }
                if (line ~ /assume[[:space:]]*\([[:space:]]*$/) carry="assume("
                else if (line ~ /assume[[:space:]]*$/) carry="assume"
                else carry=""
            }
            END { if (bad) exit 1 }
        ' {} + || return 1
        collect_qualified_assumptions "$tree" > "$tree.qualified" || return 1
    done
    [[ -z $(find "$suite" -name '*.py' -print -quit) ]] || return 1
    diff -u original.qualified with-directives.qualified || return 1
    diff -u original.qualified verified.qualified || return 1
    collect_assumptions verified > assumptions.actual || return 1
    diff -u - assumptions.actual <<'ASSUMPTIONS' || return 1
raw_vec/mod.rs|cap_upcast_preserves_value|assume(UsizeNoHighBit::as_inner(upcast(c)) == c.as_inner());
raw_vec/mod.rs|finish_grow|assume(take(allocLayout.size(), bytes) == before);
raw_vec/mod.rs|subtype_layout|assume(std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>());
vec/into_iter.rs|as_mut_slice|assume(lifetime_inclusion('a, lft_of_type::<T>()) && lifetime_inclusion('a, lft_of_type::<A>()));
vec/into_iter.rs|vec::into_iter::IntoIter_share_full|assume(lifetime_inclusion(k, lft_of_type::<T>()) && lifetime_inclusion(k, lft_of_type::<A>()));
vec/mod.rs|Vec_len_upcast|assume(widened.len == v.len);
vec/mod.rs|upcast_prefix|assume(vals__of_u8s_::<T1>(bs, 1) == [some(w)]);
ASSUMPTIONS
    awk '
        /let r = self\.alloc\.grow\/\*@::<A, .a>@\*\/\(ptr, old_layout, new_layout\);/ { state=1; next }
        state==1 && /^[[:space:]]*\/\*@$/ { next }
        state==1 && /^[[:space:]]*match r \{$/ { state=2; next }
        state==2 && /^[[:space:]]*Result::Ok\(p\) => \{$/ { state=3; next }
        state==3 && /assert array_at_lft_\(alloc_id.lft, p.as_ptr\(\) as \*u8, \?new_size, \?bytes\);/ { state=4; next }
        state==4 && /assume\(take\(allocLayout.size\(\), bytes\) == before\);/ { matched++; state=0; next }
        state { exit 1 }
        END { if (matched != 1) exit 1 }
    ' verified/raw_vec/mod.rs
}

set_unwind_args() {
    local arg
    unwind_args=()
    for arg in "${rustc_args[@]}"; do
        if [[ $arg == -Cpanic=abort ]]; then
            unwind_args+=(-Cpanic=unwind)
        else
            unwind_args+=("$arg")
        fi
    done
}

stage_unwind() {
    # In the strict check the caller supplies a live allocation token. This
    # leaves the callee's function-lifetime token available on both exits.
    # Keep the runtime body and compare the staged copy with native refinement.
    mkdir -p unwind-verified unwind-native-base
    cp -R verified/. unwind-verified/
    awk '
        /^    pub\(super\) fn forget_allocation_drop_remaining\(&mut self\)$/ {
            target=1; signatures++; sub(/ fn /, " unsafe fn ")
        }
        target && /exists::<bool>\(\?strict\) &\*& exists::<real>/ {
            modes++
            print "        exists::<bool>(?strict) &*& strict == true &*& exists::<real>(?credit) &*&"
            next
        }
        target && /^    \/\*@$/ {
            opening=$0; getline
            if ($0 == "    safety_proof {") { proof=1; proofs++; next }
            print opening
        }
        proof {
            if ($0 == "    @*/") { proof=0; target=0 }
            next
        }
        /^    fn fold<B, F>\(/ { fold=1; fold_sigs++ }
        fold && $0 == "        if T::IS_ZST {" {
            fold_zst++
            print "        //@ assert [1/2]points_to_::<T>(?tmp_slot1, _) &*& [1/2]points_to_::<T>(?tmp_slot2, _);"
            print "        if core::mem::size_of::<T>() == 0 {"
            next
        }
        fold && index($0, "*callback_addr |-> ?callback &*& <F>.own(currentThread, callback);") {
            fold_invs++
            sub(/;$/, " \\&*\\& [1/2]points_to_::<T>(tmp_slot1, _) \\&*\\& [1/2]points_to_::<T>(tmp_slot2, _);")
        }
        fold && /^    }$/ { fold=0 }
        { print }
        END {
            if (signatures != 1 || modes != 1 || proofs != 1 || target || proof ||
                fold_sigs != 1 || fold_zst != 1 || fold_invs != 2 || fold) exit 1
        }
    ' verified/vec/into_iter.rs > unwind-verified/vec/into_iter.rs
    awk '
        $0 == "    src.forget_allocation_drop_remaining();" {
            calls++; print "    unsafe { src.forget_allocation_drop_remaining(); }"; next
        }
        { print }
        END { if (calls != 1) exit 1 }
    ' verified/vec/in_place_collect.rs > unwind-verified/vec/in_place_collect.rs
    cp -R with-directives/. unwind-native-base/
    awk '
        /^    fn fold<B, F>\(/ { fold=1; fold_sigs++ }
        fold && $0 == "        if T::IS_ZST {" {
            fold_zst++
            print "        if core::mem::size_of::<T>() == 0 {"
            next
        }
        fold && /^    }$/ { fold=0 }
        { print }
        END { if (fold_sigs != 1 || fold_zst != 1 || fold) exit 1 }
    ' with-directives/vec/into_iter.rs > unwind-native-base/vec/into_iter.rs
    cp -- unwind-verified/vec/in_place_collect.rs unwind-native-base/vec/in_place_collect.rs
}

run_unwind_vf() {
    set_unwind_args
    "$stock_vf/bin/verifast" -skip_specless_fns -allow_dead_code -allow_assume -verbose 1 \
        -extern_spec std=alloc-intrinsics.rsspec \
        -focus "$1" -rustc_args "${unwind_args[*]} -Aincomplete_include" unwind-verified/lib.rs
}

run_unwind_body() {
    local label=$1 target=unwind-verified/$2 signature=$3 body=$4 native=${5:-$4} line
    line=$(awk -v signature="$signature" '
        index($0, signature) { print NR; matches++ }
        END { if (matches != 1) exit 1 }
    ' "$target") || return 1
    if run_unwind_vf "$target:$line" > "$label.vf" 2>&1 && grep -q '^0 errors found' "$label.vf" &&
        require_rust_body "$label.vf" unwind.rc "$body" "$native"; then
        printf 'PASS  focused unwind %s (%s)\n' "$label" "$(tail -1 "$label.vf")"
    else
        diagnostic "$label.vf"
        return 1
    fi
}

run_unwind_check() {
    stage_unwind || return 1
    run_refinement unwind-native-base/lib.rs unwind-verified/lib.rs > unwind.rc 2>&1 || { diagnostic unwind.rc; return 1; }
    run_unwind_body forget vec/into_iter.rs 'fn forget_allocation_drop_remaining(' \
        'vec::into_iter::IntoIter::<T, A>::forget_allocation_drop_remaining' || return 1
    run_unwind_body dealloc_only vec/into_iter.rs 'unsafe fn dealloc_only(' \
        'vec::into_iter::IntoIter::<T, A>::dealloc_only' || return 1
    run_unwind_body forget_dealloc vec/into_iter.rs 'pub(crate) fn forget_remaining_elements_and_dealloc(' \
        'vec::into_iter::IntoIter::<T, A>::forget_remaining_elements_and_dealloc' || return 1
    run_unwind_body raw_inner_ptr raw_vec/mod.rs 'const fn ptr<T>(' 'raw_vec::RawVecInner::<A>::ptr' || return 1
    run_unwind_body raw_ptr raw_vec/mod.rs 'pub(crate) const fn ptr(' 'raw_vec::RawVec::<T, A>::ptr' || return 1
    run_unwind_body vec_mut_ptr vec/mod.rs 'pub const fn as_mut_ptr(' 'vec::Vec::<T, A>::as_mut_ptr' || return 1
    run_unwind_body extract_callback vec/extract_if.rs 'fn call_extract_pred__VeriFast_wrapper' \
        vec::extract_if::call_extract_pred__VeriFast_wrapper || return 1
    run_unwind_body extract_next vec/extract_if.rs 'fn next<' \
        "vec::extract_if::<vec::extract_if::ExtractIf<'a, T, F, A> as core::iter::Iterator>::next" \
        "<vec::extract_if::ExtractIf<'_, T, F, A> as core::iter::Iterator>::next" || return 1
    # Stock VeriFast 26.10 models Rust's double-panic `UnwindAction::Terminate`
    # cleanup abort (`A::drop` unwinding inside post-loop deallocation followed
    # by `F::drop` unwinding) as a normal unwind return, leaking `accum`.
    # After verifying `dealloc_only` and `forget_remaining_elements_and_dealloc`
    # above with full unwind contracts, check `IntoIter::fold` under strict
    # `-Cpanic=unwind` for arbitrary panicking callbacks `F` (ZST & non-ZST)
    # and panicking `F::drop`, treating post-loop deallocation as non-unwinding
    # per `core::alloc::Allocator` (`library/core/src/alloc/mod.rs:212-215`).
    awk '
        /^    pub\(crate\) fn forget_remaining_elements_and_dealloc\(self\)$/ { in_fn=1 }
        in_fn && $0 == "    //@ on_unwind_ens thread_token(currentThread);" {
            print "    //@ on_unwind_ens false;"
            in_fn=0; replaced++; next
        }
        { print }
        END { if (replaced != 1) exit 1 }
    ' unwind-verified/vec/into_iter.rs > unwind-verified/vec/into_iter.fold.rs
    mv -- unwind-verified/vec/into_iter.fold.rs unwind-verified/vec/into_iter.rs
    run_unwind_body fold vec/into_iter.rs 'fn fold<B, F>(' \
        'vec::into_iter::<vec::into_iter::IntoIter<T, A> as core::iter::Iterator>::fold' \
        '<vec::into_iter::IntoIter<T, A> as core::iter::Iterator>::fold'
}

require_targets() {
    local vf_log=$1 rc_log=$2 method native_def
    require_rust_body "$vf_log" "$rc_log" 'raw_vec::RawVec::<T>::new'
    for method in new_in with_capacity_in with_capacity_zeroed_in from_nonnull_in from_raw_parts_in reserve ptr; do
        require_rust_body "$vf_log" "$rc_log" "raw_vec::RawVec::<T, A>::$method"
    done
    for method in reserve reserve::do_reserve_and_handle grow_amortized try_allocate_in with_capacity_zeroed_in; do
        require_rust_body "$vf_log" "$rc_log" "raw_vec::RawVecInner::<A>::$method"
    done
    require_rust_body "$vf_log" "$rc_log" raw_vec::handle_error
    native_def='<raw_vec::RawVec<T, A> as core::ops::Drop>::drop'
    require_rust_body "$vf_log" "$rc_log" "raw_vec::$native_def" "$native_def"

    for method in new with_capacity from_parts; do
        require_rust_body "$vf_log" "$rc_log" "vec::Vec::<T>::$method"
    done
    for method in new_in with_capacity_in from_raw_parts_in len capacity as_ptr as_mut_ptr set_len reserve \
        append_elements_unreserved append_elements extend_desugared; do
        require_rust_body "$vf_log" "$rc_log" "vec::Vec::<T, A>::$method"
    done
    native_def='<vec::Vec<T, A> as core::iter::IntoIterator>::into_iter'
    require_rust_body "$vf_log" "$rc_log" "vec::$native_def" "$native_def"
    native_def='<vec::Vec<T, A> as core::ops::Drop>::drop'
    require_rust_body "$vf_log" "$rc_log" "vec::$native_def" "$native_def"
    require_rust_body "$vf_log" "$rc_log" 'collections::vec_deque::VecDeque::<T, A>::from_contiguous_raw_parts_in'
    require_rust_body "$vf_log" "$rc_log" "vec::extract_if::ExtractIf::<'a, T, F, A>::new" \
        "vec::extract_if::ExtractIf::<'_, T, F, A>::new"
    require_rust_body "$vf_log" "$rc_log" vec::extract_if::call_extract_pred__VeriFast_wrapper
    require_rust_body "$vf_log" "$rc_log" "vec::extract_if::<vec::extract_if::ExtractIf<'a, T, F, A> as core::iter::Iterator>::next" \
        "<vec::extract_if::ExtractIf<'_, T, F, A> as core::iter::Iterator>::next"
    require_rust_body "$vf_log" "$rc_log" "vec::extract_if::<vec::extract_if::ExtractIf<'a, T, F, A> as core::ops::Drop>::drop" \
        "<vec::extract_if::ExtractIf<'_, T, F, A> as core::ops::Drop>::drop"

    for method in as_slice as_mut_slice forget_allocation_drop_remaining into_vecdeque as_raw_mut_slice \
        forget_remaining_elements forget_remaining_elements_and_dealloc dealloc_only; do
        require_rust_body "$vf_log" "$rc_log" "vec::into_iter::IntoIter::<T, A>::$method"
    done
    require_rust_body "$vf_log" "$rc_log" vec::into_iter::drop_with_guard
    require_rust_body "$vf_log" "$rc_log" \
        "vec::into_iter::<vec::into_iter::IntoIterDropGuard<'a, T, A> as core::ops::Drop>::drop" \
        "<vec::into_iter::IntoIterDropGuard<'_, T, A> as core::ops::Drop>::drop"
    for method in next size_hint advance_by fold __iterator_get_unchecked; do
        native_def="<vec::into_iter::IntoIter<T, A> as core::iter::Iterator>::$method"
        require_rust_body "$vf_log" "$rc_log" "vec::into_iter::$native_def" "$native_def"
    done
    for method in next_back advance_back_by; do
        native_def="<vec::into_iter::IntoIter<T, A> as core::iter::DoubleEndedIterator>::$method"
        require_rust_body "$vf_log" "$rc_log" "vec::into_iter::$native_def" "$native_def"
    done
    native_def='<vec::Vec<T, A> as vec::spec_extend::SpecExtend<T, I>>::spec_extend'
    require_rust_body "$vf_log" "$rc_log" "vec::spec_extend::$native_def" "$native_def"
    native_def='<vec::Vec<T, A1> as vec::spec_extend::SpecExtend<T, vec::into_iter::IntoIter<T, A2>>>::spec_extend'
    require_rust_body "$vf_log" "$rc_log" "vec::spec_extend::$native_def" "$native_def"
    require_rust_body "$vf_log" "$rc_log" vec::spec_extend::append_into_iter__VeriFast_wrapper
    require_rust_body "$vf_log" "$rc_log" vec::spec_extend::append_shared_slice__VeriFast_wrapper
    require_rust_body "$vf_log" "$rc_log" "vec::spec_extend::<vec::Vec<T, A> as vec::spec_extend::SpecExtend<&'a T, core::slice::Iter<'a, T>>>::spec_extend" \
        "<vec::Vec<T, A> as vec::spec_extend::SpecExtend<&'_ T, core::slice::Iter<'_, T>>>::spec_extend"
    native_def='<vec::Vec<T> as vec::spec_from_iter_nested::SpecFromIterNested<T, I>>::from_iter'
    require_rust_body "$vf_log" "$rc_log" "vec::spec_from_iter_nested::$native_def" "$native_def"
    require_rust_body "$vf_log" "$rc_log" vec::spec_extend::extend_default__VeriFast_wrapper
    require_rust_body "$vf_log" "$rc_log" vec::spec_from_iter_nested::initialize_first__VeriFast_wrapper
    require_rust_body "$vf_log" "$rc_log" vec::shift_left__VeriFast_wrapper
    native_def='<vec::Vec<T> as vec::spec_from_iter::SpecFromIter<T, vec::into_iter::IntoIter<T>>>::from_iter'
    require_rust_body "$vf_log" "$rc_log" "vec::spec_from_iter::$native_def" "$native_def"
    require_rust_body "$vf_log" "$rc_log" vec::spec_from_iter::collect_into_vec__VeriFast_wrapper
    for method in i8 u8 '()'; do
        native_def="<$method as vec::spec_from_elem::SpecFromElem>::from_elem"
        require_rust_body "$vf_log" "$rc_log" "vec::spec_from_elem::$native_def" "$native_def"
    done
    for method in i8 byte unit; do
        require_rust_body "$vf_log" "$rc_log" "vec::spec_from_elem::repeated_${method}__VeriFast_wrapper"
    done
}

collect_wrapper_contracts() {
    find verified -type f -name '*.rs' -print0 | sort -z | xargs -0 awk '
        FNR==1 { if (wrapper) exit 1 }
        /^(pub\(super\) )?(const )?(unsafe )?fn [[:alnum:]_]+__VeriFast_wrapper[<(]/ {
            if (wrapper) exit 1
            contract=FILENAME "\n"
            trusted=0
            wrapper=1
        }
        wrapper { contract=contract $0 "\n" }
        wrapper && /assume_correct/ { trusted=1 }
        wrapper && /^}$/ {
            if (trusted) printf "%s", contract
            wrapper=0
        }
        END { if (wrapper) exit 1 }
    '
}

collect_wrapper_sites() {
    find verified -type f -name '*.rs' -exec awk '
        FNR==1 { fn="" }
        /^[[:space:]]*\/\// && !/assume_correct|__VeriFast_wrapper/ { next }
        match($0, /^[[:space:]]*([[:alnum:]_(),]+ )*fn [[:alnum:]_]+/) {
            fn=substr($0,RSTART,RLENGTH); sub(/^.*fn /,"",fn)
        }
        /assume_correct|__VeriFast_wrapper/ {
            print FILENAME "|" fn "|" $0
        }
    ' {} + | sort
}

audit_wrappers() {
    awk '
        /^inductive append_mode<T>/ { copying=1; found++ }
        copying && /^pred<T, A> <Vec<T, A>>.own/ { copying=0 }
        copying { print }
        END { if (found != 1 || copying) exit 1 }
    ' verified/vec/mod.rs > append-source.actual || return 1
    diff -u - append-source.actual <<'APPEND' || return 1
inductive append_mode<T> = append_move(list<T>, real) | append_clone(lifetime_t, real);

pred append_source<T>(t: thread_id_t, p: *T, n: usize, mode: append_mode<T>, transfer: bool) =
    match mode {
        append_move(values, f) => if n == 0 { values == [] } else {
            [f]p[..n] |-> values &*& if transfer { foreach(values, own(t)) } else { true }
        },
        append_clone(k, q) => [q]lifetime_token(k) &*& [_]array_share(k, t, p, n) &*&
            [_]std::ch24_trivial_clone_slice(k, t, p, n)
    };

APPEND
    collect_wrapper_contracts > wrappers.actual || return 1
    diff -u - wrappers.actual <<'WRAPPERS' || return 1
verified/vec/extract_if.rs
unsafe fn bounded_extract_range__VeriFast_wrapper<R: RangeBounds<usize>>(range: R, old_len: usize) -> Range<usize>
//@ req thread_token(currentThread) &*& <R>.own(currentThread, range);
//@ ens thread_token(currentThread) &*& result.start <= result.end &*& result.end <= old_len;
//@ on_unwind_ens thread_token(currentThread);
//@ assume_correct
{
    slice::range(range, ..old_len)
}
verified/vec/into_iter.rs
pub(super) unsafe fn iter_len__VeriFast_wrapper<T, A: Allocator>(iter: *const IntoIter<T, A>) -> usize
//@ req [?f]iter_fields::<T, A>(iter, ?v) &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& [?fb]raw_vec::backing_block::<T>(?id, base_ptr(v), v.cap) &*& live_alloc::<A>(?mode, id);
//@ ens [f]iter_fields::<T, A>(iter, v) &*& [g]vec::into_iter::iter_range(v, front, count) &*& [fb]raw_vec::backing_block::<T>(id, base_ptr(v), v.cap) &*& live_alloc::<A>(mode, id) &*& result == count;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { (&*iter).len() }
}
verified/vec/into_iter.rs
unsafe fn iter_len_mut__VeriFast_wrapper<'a, 'b, T, A: Allocator>(iter: (&'a &'b mut IntoIter<T, A>,)) -> usize
//@ req [?f](*iter.0 |-> ?inner) &*& *inner |-> ?v &*& [?g]vec::into_iter::iter_range(v, ?front, ?count) &*& [?fb]raw_vec::backing_allocation::<T, A>(?at, v.alloc, ?id, base_ptr(v), v.cap);
//@ ens [f](*iter.0 |-> inner) &*& *inner |-> v &*& [g]vec::into_iter::iter_range(v, front, count) &*& [fb]raw_vec::backing_allocation::<T, A>(at, v.alloc, id, base_ptr(v), v.cap) &*& result == count;
//@ on_unwind_ens false;
//@ assume_correct
{
    <&mut IntoIter<T, A> as ExactSizeIterator>::len(iter.0)
}
verified/vec/into_iter.rs
unsafe fn offset_from_unsigned__VeriFast_wrapper<T, A>(end: *const T, start: *const T) -> usize
/*@
req exists::<pair<usize, usize>>(pair(?n, ?off)) &*& 0 <= n &*& std::mem::size_of::<T>() > 0 &*&
    end == start + n &*& pointer_within_limits(start) == true &*& pointer_within_limits(end) == true &*&
    n * std::mem::size_of::<T>() <= isize::MAX &*&
    if n == 0 {
        ens result == 0
        on_unwind_ens false
    } else {
        [?fa]raw_vec::backing_block::<T>(?id, ?base, ?cap) &*& live_alloc::<A>(?mode, id) &*&
        start == base + off &*& 0 <= off &*& off + n <= cap &*&
        ens result == n &*& [fa]raw_vec::backing_block::<T>(id, base, cap) &*& live_alloc::<A>(mode, id)
        on_unwind_ens false
    };
@*/
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { end.offset_from_unsigned(start) }
}
verified/vec/into_iter.rs
fn pointer_address__VeriFast_wrapper<T>(p: *const T) -> usize
//@ req true;
//@ ens result == p as usize;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.addr()
}
verified/vec/into_iter.rs
fn mutable_pointer_address__VeriFast_wrapper<T>(p: *mut T) -> usize
//@ req true;
//@ ens result == p as usize;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.addr()
}
verified/vec/into_iter.rs
fn pointer_eq__VeriFast_wrapper<T>(left: *mut T, right: *mut T) -> bool
//@ req true;
//@ ens result == (left as usize == right as usize);
//@ on_unwind_ens false;
//@ assume_correct
{
    left == right
}
verified/vec/into_iter.rs
pub(super) fn pointer_ne__VeriFast_wrapper<T>(left: *mut T, right: *mut T) -> bool
//@ req true;
//@ ens result == (left as usize != right as usize);
//@ on_unwind_ens false;
//@ assume_correct
{
    left != right
}
verified/vec/into_iter.rs
fn cast_mut__VeriFast_wrapper<T>(p: *const T) -> *mut T
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.cast_mut()
}
verified/vec/into_iter.rs
fn same_type_cast__VeriFast_wrapper<T>(p: *const T) -> *const T
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
//@ assume_correct
{
    p.cast::<T>()
}
verified/vec/into_iter.rs
fn wrapping_byte_sub__VeriFast_wrapper<T>(end: *const T, count: usize) -> *const T
//@ req true;
//@ ens result as usize == std::num::wrapping_sub_usize(end as usize, count) &*& (result as pointer).metadata == pointer_metadata_none;
//@ on_unwind_ens false;
//@ assume_correct
{
    end.wrapping_byte_sub(count)
}
verified/vec/into_iter.rs
fn wrapping_byte_decrement__VeriFast_wrapper<T>(end: *const T) -> *const T
//@ req true;
//@ ens result as usize == std::num::wrapping_sub_usize(end as usize, 1) &*& (result as pointer).metadata == pointer_metadata_none;
//@ on_unwind_ens false;
//@ assume_correct
{
    end.wrapping_byte_sub(1)
}
verified/vec/into_iter.rs
unsafe fn non_null_add__VeriFast_wrapper<T, A>(p: NonNull<T>, n: usize) -> NonNull<T>
/*@
req 0 <= n &*& n * std::mem::size_of::<T>() <= isize::MAX &*&
    pointer_within_limits(p.as_ptr() + n) == true &*& (p.as_ptr() + n) as usize != 0 &*&
    if n == 0 || std::mem::size_of::<T>() == 0 {
        ens result.as_ptr() == p.as_ptr() + n
        on_unwind_ens false
    } else {
        exists::<usize>(?off) &*&
        [?fa]raw_vec::backing_allocation::<T, A>(?at, ?alloc, ?id, ?base, ?cap) &*&
        p.as_ptr() == base + off &*& 0 <= off &*& off + n <= cap &*&
        ens result.as_ptr() == p.as_ptr() + n &*& [fa]raw_vec::backing_allocation::<T, A>(at, alloc, id, base, cap)
        on_unwind_ens false
    };
@*/
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(n) }
}
verified/vec/into_iter.rs
unsafe fn non_null_increment__VeriFast_wrapper<T, A>(p: NonNull<T>) -> NonNull<T>
/*@
req std::mem::size_of::<T>() <= isize::MAX &*&
    pointer_within_limits(p.as_ptr() + 1) == true &*& (p.as_ptr() + 1) as usize != 0 &*&
    if std::mem::size_of::<T>() == 0 {
        ens result.as_ptr() == p.as_ptr() + 1
        on_unwind_ens false
    } else {
        exists::<usize>(?off) &*&
        [?fa]raw_vec::backing_allocation::<T, A>(?at, ?alloc, ?id, ?base, ?cap) &*&
        p.as_ptr() == base + off &*& 0 <= off &*& off + 1 <= cap &*&
        ens result.as_ptr() == p.as_ptr() + 1 &*& [fa]raw_vec::backing_allocation::<T, A>(at, alloc, id, base, cap)
        on_unwind_ens false
    };
@*/
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.add(1) }
}
verified/vec/into_iter.rs
unsafe fn non_null_read__VeriFast_wrapper<T>(p: NonNull<T>) -> T
//@ req [?f](*p.as_ptr() |-> ?value);
//@ ens [f](*p.as_ptr() |-> value) &*& result == value;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.read() }
}
verified/vec/into_iter.rs
unsafe fn take_manually_drop__VeriFast_wrapper<A>(slot: &mut ManuallyDrop<A>) -> A
//@ req *slot |-> ?alloc;
//@ ens *slot |-> alloc &*& result == alloc;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ManuallyDrop::take(slot) }
}
verified/vec/into_iter.rs
unsafe fn non_null_offset__VeriFast_wrapper<T, A>(end: NonNull<T>, start: NonNull<T>) -> usize
/*@
req exists::<pair<usize, usize>>(pair(?n, ?off)) &*& 0 <= n &*& std::mem::size_of::<T>() > 0 &*&
    end.as_ptr() == start.as_ptr() + n &*&
    pointer_within_limits(start.as_ptr()) == true &*& pointer_within_limits(end.as_ptr()) == true &*&
    n * std::mem::size_of::<T>() <= isize::MAX &*&
    if n == 0 {
        ens result == 0
        on_unwind_ens false
    } else {
        [?fa]raw_vec::backing_allocation::<T, A>(?at, ?alloc, ?id, ?base, ?cap) &*&
        start.as_ptr() == base + off &*& 0 <= off &*& off + n <= cap &*&
        ens result == n &*& [fa]raw_vec::backing_allocation::<T, A>(at, alloc, id, base, cap)
        on_unwind_ens false
    };
@*/
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { end.offset_from_unsigned(start) }
}
verified/vec/into_iter.rs
unsafe fn shared_slice__VeriFast_wrapper<'a, T>(p: *const T, count: usize) -> &'a [T]
/*@
req [?q]lifetime_token('a) &*& [_]array_share('a, currentThread, p, count) &*&
    p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
    count * std::mem::size_of::<T>() <= isize::MAX;
@*/
/*@
ens [q]lifetime_token('a) &*& [_](<[T]>.share)('a, currentThread, result) &*&
    result as *T == p &*& result.len() == count;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { slice::from_raw_parts(p, count) }
}
verified/vec/into_iter.rs
fn advance_result__VeriFast_wrapper(rest: usize) -> Result<(), NonZero<usize>>
//@ req true;
/*@
ens std::result::Result_own::<(), std::num::NonZero<usize>>(currentThread, result) &*& match result {
    Result::Ok(u) => rest == 0,
    Result::Err(n) => rest != 0 &*& n.get() == rest
};
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    NonZero::new(rest).map_or(Ok(()), Err)
}
verified/vec/into_iter.rs
fn exact_hint__VeriFast_wrapper(count: usize) -> (usize, Option<usize>)
//@ req true;
//@ ens <(usize, std::option::Option<usize>)>.own(currentThread, result) &*& result.0 == count &*& result.1 == std::option::Option::Some(count);
//@ on_unwind_ens false;
//@ assume_correct
{
    (count, Some(count))
}
verified/vec/into_iter.rs
fn dangling__VeriFast_wrapper<T>() -> NonNull<T>
//@ req true;
//@ ens result.as_ptr() == std::mem::align_of::<T>() as *T;
//@ on_unwind_ens false;
/*@ safety_proof { let p = call(); std::ptr::close_NonNull_own::<T>(_t, p); } @*/
//@ assume_correct
{
    NonNull::dangling()
}
verified/vec/into_iter.rs
unsafe fn fold_element__VeriFast_wrapper<B, T, F: FnMut(B, T) -> B>(f: &mut F, accum: B, elem: T) -> B
/*@
req thread_token(currentThread) &*& *f |-> ?before &*& <F>.own(currentThread, before) &*&
    <B>.own(currentThread, accum) &*& <T>.own(currentThread, elem);
@*/
/*@
ens thread_token(currentThread) &*& *f |-> ?after &*& <F>.own(currentThread, after) &*&
    <B>.own(currentThread, result);
@*/
//@ on_unwind_ens thread_token(currentThread) &*& *f |-> ?after &*& <F>.own(currentThread, after);
//@ assume_correct
{
    <F as FnMut<(B, T)>>::call_mut(f, (accum, elem))
}
verified/vec/mod.rs
unsafe fn size_hint_lower__VeriFast_wrapper<I: Iterator>(it: &I) -> usize
//@ req thread_token(?t) &*& [_](<I>.share)(?k, t, it) &*& [?f]lifetime_token(k);
//@ ens thread_token(t) &*& [f]lifetime_token(k) &*& 0 <= result &*& result <= usize::MAX;
//@ assume_correct
{
    it.size_hint().0
}
verified/vec/mod.rs
fn saturating_add_one__VeriFast_wrapper(n: usize) -> usize
//@ req n <= usize::MAX;
//@ ens result == if n == usize::MAX { n } else { n + 1 };
//@ assume_correct
{
    n.saturating_add(1)
}
verified/vec/mod.rs
unsafe fn copy_append_elements__VeriFast_wrapper<T>(source: *const T, destination: *mut T, count: usize)
/*@
req exists::<append_mode<T>>(?mode) &*& 0 < count &*&
    append_source(currentThread, source, count, mode, true) &*& destination[..count] |-> _;
@*/
/*@
ens append_source(currentThread, source, count, mode, false) &*&
    destination[..count] |-> ?values &*& foreach(values, own(currentThread)) &*&
    match mode { append_move(xs, f) => values == xs, append_clone(k, q) => true };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(source, destination, count) }
}
verified/vec/mod.rs
const unsafe fn drop_in_place_slice__VeriFast_wrapper<T: [const] Destruct>(s: *mut [T])
//@ req thread_token(?t) &*& *s |-> ?v &*& <[T]>.own(t, v);
//@ ens thread_token(t) &*& *s |-> _;
//@ assume_correct
{
    #![rustc_const_unstable(feature = "const_heap", issue = "79597")]
    unsafe { s.drop_in_place() }
}
verified/vec/mod.rs
fn wrapping_byte_add__VeriFast_wrapper<T>(p: *mut T, count: usize) -> *mut T
//@ req true;
/*@
ens result as usize == (if p as usize + count <= usize::MAX {
    p as usize + count
} else {
    p as usize + count - (usize::MAX + 1)
}) &*& (result as pointer).metadata == pointer_metadata_none;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    p.wrapping_byte_add(count)
}
verified/vec/mod.rs
unsafe fn into_iter_allocator__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> &A
/*@
req exists::<lifetime_t>(?k) &*& [?q]lifetime_token(k) &*& [_]points_to_shared(k, source.0, ?v);
@*/
//@ ens [q]lifetime_token(k) &*& [_]points_to_shared(k, result, v.buf.inner.alloc);
//@ on_unwind_ens false;
//@ assume_correct
{
    source.0.allocator()
}
verified/vec/mod.rs
unsafe fn into_iter_non_null__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> NonNull<T>
//@ req [?f](*source.0 |-> ?v);
//@ ens [f](*source.0 |-> v) &*& result.as_ptr() == v.buf.inner.ptr.as_ptr() as *T;
//@ on_unwind_ens false;
//@ assume_correct
{
    source.0.buf.non_null()
}
verified/vec/mod.rs
unsafe fn into_iter_len__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> usize
//@ req [?f](*source.0 |-> ?v) &*& v.len <= std::mem::MAX_SLICE_LEN::<T>();
//@ ens [f](*source.0 |-> v) &*& result == v.len;
//@ on_unwind_ens false;
//@ assume_correct
{
    source.0.len()
}
verified/vec/mod.rs
unsafe fn into_iter_capacity__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> usize
//@ req [?f](*source.0 |-> ?v);
//@ ens [f](*source.0 |-> v) &*& result == logical_cap(v);
//@ on_unwind_ens false;
//@ assume_correct
{
    source.0.buf.capacity()
}
verified/vec/spec_extend.rs
pub(super) fn trivial_clone_source__VeriFast_wrapper<'a, T: TrivialClone>(iterator: slice::Iter<'a, T>) -> &'a [T]
//@ req <std::slice::Iter<'a, T>>.own(currentThread, iterator);
/*@
ens 0 <= result.len() &*& [_](<[T]>.share)('a, currentThread, result) &*&
    [_]array_share('a, currentThread, result as *T, result.len()) &*&
    [_]std::ch24_trivial_clone_slice('a, currentThread, result as *T, result.len());
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    iterator.as_slice()
}
verified/vec/spec_from_elem.rs
fn i8_byte__VeriFast_wrapper(elem: i8) -> u8
//@ req true;
//@ ens result == (if elem < 0 { elem + 256 } else { elem }) &*& std::ch24_decode_i8(result) == elem;
//@ on_unwind_ens false;
//@ assume_correct
{
    elem as u8
}
WRAPPERS
    collect_wrapper_sites > wrapper-sites.actual || return 1
    diff -u - wrapper-sites.actual <<'SITES'
verified/alloc.rs|handle_alloc_error|//@ assume_correct
verified/collections/mod.rs|kind|    //@ assume_correct
verified/vec/extract_if.rs|bounded_extract_range__VeriFast_wrapper|//@ assume_correct
verified/vec/extract_if.rs|bounded_extract_range__VeriFast_wrapper|unsafe fn bounded_extract_range__VeriFast_wrapper<R: RangeBounds<usize>>(range: R, old_len: usize) -> Range<usize>
verified/vec/extract_if.rs|call_extract_pred__VeriFast_wrapper|unsafe fn call_extract_pred__VeriFast_wrapper<'slot, 'filter, T, F: FnMut(&'slot mut T) -> bool>(
verified/vec/extract_if.rs|drop|                super::shift_left__VeriFast_wrapper::<T, A>(source, destination, self.old_len - self.idx);
verified/vec/extract_if.rs|new|        let Range { start, end } = unsafe { bounded_extract_range__VeriFast_wrapper(range, old_len) };
verified/vec/extract_if.rs|next|                drained = unsafe { call_extract_pred__VeriFast_wrapper/*@::<'callback, T, F, 's>@*/(&mut self.pred, cur) };
verified/vec/into_iter.rs|__iterator_get_unchecked|        let value = unsafe { non_null_read__VeriFast_wrapper(non_null_add__VeriFast_wrapper::<T, A>(self.ptr, i)) };
verified/vec/into_iter.rs|advance_back_by|            cast_mut__VeriFast_wrapper(same_type_cast__VeriFast_wrapper(self.end)).cast_slice(step_size)
verified/vec/into_iter.rs|advance_back_by|            dangling__VeriFast_wrapper::<T>().as_ptr().cast_slice(step_size)
verified/vec/into_iter.rs|advance_back_by|            self.end = wrapping_byte_sub__VeriFast_wrapper(self.end, step_size);
verified/vec/into_iter.rs|advance_back_by|        advance_result__VeriFast_wrapper(n - step_size)
verified/vec/into_iter.rs|advance_back_by|        let step_size = unsafe { iter_len_mut__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(args) }.min(n);
verified/vec/into_iter.rs|advance_by|            self.end = wrapping_byte_sub__VeriFast_wrapper(self.end, step_size);
verified/vec/into_iter.rs|advance_by|            self.ptr = unsafe { non_null_add__VeriFast_wrapper::<T, A>(self.ptr, step_size) };
verified/vec/into_iter.rs|advance_by|        advance_result__VeriFast_wrapper(n - step_size)
verified/vec/into_iter.rs|advance_by|        let step_size = unsafe { iter_len_mut__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(args) }.min(n);
verified/vec/into_iter.rs|advance_result__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|advance_result__VeriFast_wrapper|fn advance_result__VeriFast_wrapper(rest: usize) -> Result<(), NonZero<usize>>
verified/vec/into_iter.rs|as_raw_mut_slice|        let len = unsafe { iter_len_mut__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(args) };
verified/vec/into_iter.rs|as_slice|        let count = unsafe { iter_len__VeriFast_wrapper(self) };
verified/vec/into_iter.rs|as_slice|        unsafe { shared_slice__VeriFast_wrapper/*@::<'a, T>@*/(p, count) }
verified/vec/into_iter.rs|cast_mut__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|cast_mut__VeriFast_wrapper|fn cast_mut__VeriFast_wrapper<T>(p: *const T) -> *mut T
verified/vec/into_iter.rs|dangling__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|dangling__VeriFast_wrapper|fn dangling__VeriFast_wrapper<T>() -> NonNull<T>
verified/vec/into_iter.rs|dealloc_only|        let alloc = unsafe { take_manually_drop__VeriFast_wrapper(&mut self.alloc) };
verified/vec/into_iter.rs|exact_hint__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|exact_hint__VeriFast_wrapper|fn exact_hint__VeriFast_wrapper(count: usize) -> (usize, Option<usize>)
verified/vec/into_iter.rs|fold_element__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|fold_element__VeriFast_wrapper|unsafe fn fold_element__VeriFast_wrapper<B, T, F: FnMut(B, T) -> B>(f: &mut F, accum: B, elem: T) -> B
verified/vec/into_iter.rs|fold|                    accum = unsafe { fold_element__VeriFast_wrapper(&mut f, accum, tmp) };
verified/vec/into_iter.rs|fold|                    accum = unsafe { fold_element__VeriFast_wrapper(&mut f, accum, tmp) };
verified/vec/into_iter.rs|fold|                    let tmp = unsafe { non_null_read__VeriFast_wrapper(self.ptr) };
verified/vec/into_iter.rs|fold|                    let tmp = unsafe { non_null_read__VeriFast_wrapper(self.ptr) };
verified/vec/into_iter.rs|fold|                    self.end = wrapping_byte_decrement__VeriFast_wrapper(self.end);
verified/vec/into_iter.rs|fold|                    self.ptr = unsafe { non_null_increment__VeriFast_wrapper::<T, A>(self.ptr) };
verified/vec/into_iter.rs|fold|                if pointer_ne__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
verified/vec/into_iter.rs|fold|                if pointer_ne__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
verified/vec/into_iter.rs|into_vecdeque|                let end = offset_from_unsigned__VeriFast_wrapper::<T, A>(last, buf);
verified/vec/into_iter.rs|into_vecdeque|                let start = non_null_offset__VeriFast_wrapper::<T, A>(first, base);
verified/vec/into_iter.rs|into_vecdeque|            let count = unsafe { iter_len__VeriFast_wrapper(&*this) };
verified/vec/into_iter.rs|into_vecdeque|            let len = unsafe { iter_len__VeriFast_wrapper(&*this) };
verified/vec/into_iter.rs|into_vecdeque|        let alloc = unsafe { take_manually_drop__VeriFast_wrapper(&mut this.alloc) };
verified/vec/into_iter.rs|iter_len__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|iter_len__VeriFast_wrapper|pub(super) unsafe fn iter_len__VeriFast_wrapper<T, A: Allocator>(iter: *const IntoIter<T, A>) -> usize
verified/vec/into_iter.rs|iter_len_mut__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|iter_len_mut__VeriFast_wrapper|unsafe fn iter_len_mut__VeriFast_wrapper<'a, 'b, T, A: Allocator>(iter: (&'a &'b mut IntoIter<T, A>,)) -> usize
verified/vec/into_iter.rs|mutable_pointer_address__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|mutable_pointer_address__VeriFast_wrapper|fn mutable_pointer_address__VeriFast_wrapper<T>(p: *mut T) -> usize
verified/vec/into_iter.rs|next_back|            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
verified/vec/into_iter.rs|next_back|            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), self.end as *mut _) {
verified/vec/into_iter.rs|next_back|            self.end = wrapping_byte_decrement__VeriFast_wrapper(self.end);
verified/vec/into_iter.rs|next|            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), cast_mut__VeriFast_wrapper(self.end)) {
verified/vec/into_iter.rs|next|            if pointer_eq__VeriFast_wrapper(self.ptr.as_ptr(), self.end as *mut T) {
verified/vec/into_iter.rs|next|            self.end = wrapping_byte_decrement__VeriFast_wrapper(self.end);
verified/vec/into_iter.rs|next|            self.ptr = unsafe { non_null_increment__VeriFast_wrapper::<T, A>(old) };
verified/vec/into_iter.rs|next|        let value = unsafe { non_null_read__VeriFast_wrapper(ptr) };
verified/vec/into_iter.rs|non_null_add__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|non_null_add__VeriFast_wrapper|unsafe fn non_null_add__VeriFast_wrapper<T, A>(p: NonNull<T>, n: usize) -> NonNull<T>
verified/vec/into_iter.rs|non_null_increment__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|non_null_increment__VeriFast_wrapper|unsafe fn non_null_increment__VeriFast_wrapper<T, A>(p: NonNull<T>) -> NonNull<T>
verified/vec/into_iter.rs|non_null_offset__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|non_null_offset__VeriFast_wrapper|unsafe fn non_null_offset__VeriFast_wrapper<T, A>(end: NonNull<T>, start: NonNull<T>) -> usize
verified/vec/into_iter.rs|non_null_read__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|non_null_read__VeriFast_wrapper|unsafe fn non_null_read__VeriFast_wrapper<T>(p: NonNull<T>) -> T
verified/vec/into_iter.rs|offset_from_unsigned__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|offset_from_unsigned__VeriFast_wrapper|unsafe fn offset_from_unsigned__VeriFast_wrapper<T, A>(end: *const T, start: *const T) -> usize
verified/vec/into_iter.rs|pointer_address__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|pointer_address__VeriFast_wrapper|fn pointer_address__VeriFast_wrapper<T>(p: *const T) -> usize
verified/vec/into_iter.rs|pointer_eq__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|pointer_eq__VeriFast_wrapper|fn pointer_eq__VeriFast_wrapper<T>(left: *mut T, right: *mut T) -> bool
verified/vec/into_iter.rs|pointer_ne__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|pointer_ne__VeriFast_wrapper|pub(super) fn pointer_ne__VeriFast_wrapper<T>(left: *mut T, right: *mut T) -> bool
verified/vec/into_iter.rs|same_type_cast__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|same_type_cast__VeriFast_wrapper|fn same_type_cast__VeriFast_wrapper<T>(p: *const T) -> *const T
verified/vec/into_iter.rs|shared_slice__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|shared_slice__VeriFast_wrapper|unsafe fn shared_slice__VeriFast_wrapper<'a, T>(p: *const T, count: usize) -> &'a [T]
verified/vec/into_iter.rs|size_hint|                .wrapping_sub(mutable_pointer_address__VeriFast_wrapper(self.ptr.as_ptr()))
verified/vec/into_iter.rs|size_hint|            pointer_address__VeriFast_wrapper(self.end)
verified/vec/into_iter.rs|size_hint|            unsafe { offset_from_unsigned__VeriFast_wrapper::<T, A>(self.end, self.ptr.as_ptr()) }
verified/vec/into_iter.rs|size_hint|        exact_hint__VeriFast_wrapper(exact)
verified/vec/into_iter.rs|take_manually_drop__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|take_manually_drop__VeriFast_wrapper|unsafe fn take_manually_drop__VeriFast_wrapper<A>(slot: &mut ManuallyDrop<A>) -> A
verified/vec/into_iter.rs|wrapping_byte_decrement__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|wrapping_byte_decrement__VeriFast_wrapper|fn wrapping_byte_decrement__VeriFast_wrapper<T>(end: *const T) -> *const T
verified/vec/into_iter.rs|wrapping_byte_sub__VeriFast_wrapper|//@ assume_correct
verified/vec/into_iter.rs|wrapping_byte_sub__VeriFast_wrapper|fn wrapping_byte_sub__VeriFast_wrapper<T>(end: *const T, count: usize) -> *const T
verified/vec/mod.rs|append_elements_unreserved|                copy_append_elements__VeriFast_wrapper(other as *const T, self.as_mut_ptr().add(len), count)
verified/vec/mod.rs|copy_append_elements__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|copy_append_elements__VeriFast_wrapper|unsafe fn copy_append_elements__VeriFast_wrapper<T>(source: *const T, destination: *mut T, count: usize)
verified/vec/mod.rs|drop_in_place_slice__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|drop_in_place_slice__VeriFast_wrapper|const unsafe fn drop_in_place_slice__VeriFast_wrapper<T: [const] Destruct>(s: *mut [T])
verified/vec/mod.rs|drop|            let result = drop_in_place_slice__VeriFast_wrapper(s);
verified/vec/mod.rs|extend_desugared|                let lower = unsafe { size_hint_lower__VeriFast_wrapper(&iterator) };
verified/vec/mod.rs|extend_desugared|                self.reserve(saturating_add_one__VeriFast_wrapper(lower));
verified/vec/mod.rs|into_iter_allocator__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|into_iter_allocator__VeriFast_wrapper|unsafe fn into_iter_allocator__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> &A
verified/vec/mod.rs|into_iter_capacity__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|into_iter_capacity__VeriFast_wrapper|unsafe fn into_iter_capacity__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> usize
verified/vec/mod.rs|into_iter_len__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|into_iter_len__VeriFast_wrapper|unsafe fn into_iter_len__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> usize
verified/vec/mod.rs|into_iter_non_null__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|into_iter_non_null__VeriFast_wrapper|unsafe fn into_iter_non_null__VeriFast_wrapper<T, A: Allocator>(source: (&ManuallyDrop<Vec<T, A>>,)) -> NonNull<T>
verified/vec/mod.rs|into_iter|                let len = into_iter_len__VeriFast_wrapper(args);
verified/vec/mod.rs|into_iter|                let len = into_iter_len__VeriFast_wrapper(args);
verified/vec/mod.rs|into_iter|                wrapping_byte_add__VeriFast_wrapper(begin, len)
verified/vec/mod.rs|into_iter|            let a = into_iter_allocator__VeriFast_wrapper(args);
verified/vec/mod.rs|into_iter|            let buf = into_iter_non_null__VeriFast_wrapper(args);
verified/vec/mod.rs|into_iter|            let cap = into_iter_capacity__VeriFast_wrapper(args);
verified/vec/mod.rs|saturating_add_one__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|saturating_add_one__VeriFast_wrapper|fn saturating_add_one__VeriFast_wrapper(n: usize) -> usize
verified/vec/mod.rs|shift_left__VeriFast_wrapper|unsafe fn shift_left__VeriFast_wrapper<T, A: Allocator>(src: *const T, dst: *mut T, count: usize)
verified/vec/mod.rs|size_hint_lower__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|size_hint_lower__VeriFast_wrapper|unsafe fn size_hint_lower__VeriFast_wrapper<I: Iterator>(it: &I) -> usize
verified/vec/mod.rs|wrapping_byte_add__VeriFast_wrapper|//@ assume_correct
verified/vec/mod.rs|wrapping_byte_add__VeriFast_wrapper|fn wrapping_byte_add__VeriFast_wrapper<T>(p: *mut T, count: usize) -> *mut T
verified/vec/spec_extend.rs|append_into_iter__VeriFast_wrapper|pub(super) unsafe fn append_into_iter__VeriFast_wrapper<T, A1: Allocator, A2: Allocator>(
verified/vec/spec_extend.rs|append_shared_slice__VeriFast_wrapper|pub(super) unsafe fn append_shared_slice__VeriFast_wrapper<'a, T, A: Allocator>(
verified/vec/spec_extend.rs|extend_default__VeriFast_wrapper|pub(super) fn extend_default__VeriFast_wrapper<Element, Input, DestA>(
verified/vec/spec_extend.rs|spec_extend|        let slice = trivial_clone_source__VeriFast_wrapper/*@::<T, 'a>@*/(iterator);
verified/vec/spec_extend.rs|spec_extend|        unsafe { append_into_iter__VeriFast_wrapper(self, iterator) }
verified/vec/spec_extend.rs|spec_extend|        unsafe { append_shared_slice__VeriFast_wrapper/*@::<T, A, 'a, 'a>@*/(self, slice) }
verified/vec/spec_extend.rs|trivial_clone_source__VeriFast_wrapper|//@ assume_correct
verified/vec/spec_extend.rs|trivial_clone_source__VeriFast_wrapper|pub(super) fn trivial_clone_source__VeriFast_wrapper<'a, T: TrivialClone>(iterator: slice::Iter<'a, T>) -> &'a [T]
verified/vec/spec_from_elem.rs|from_elem|        unsafe { repeated_byte__VeriFast_wrapper(elem, n, alloc) }
verified/vec/spec_from_elem.rs|from_elem|        unsafe { repeated_i8__VeriFast_wrapper(elem, n, alloc) }
verified/vec/spec_from_elem.rs|from_elem|        unsafe { repeated_unit__VeriFast_wrapper(n, alloc) }
verified/vec/spec_from_elem.rs|i8_byte__VeriFast_wrapper|//@ assume_correct
verified/vec/spec_from_elem.rs|i8_byte__VeriFast_wrapper|fn i8_byte__VeriFast_wrapper(elem: i8) -> u8
verified/vec/spec_from_elem.rs|repeated_byte__VeriFast_wrapper|pub(super) unsafe fn repeated_byte__VeriFast_wrapper<A: Allocator>(elem: u8, n: usize, alloc: A) -> Vec<u8, A>
verified/vec/spec_from_elem.rs|repeated_i8__VeriFast_wrapper|        ptr::write_bytes(v.as_mut_ptr(), i8_byte__VeriFast_wrapper(elem), n);
verified/vec/spec_from_elem.rs|repeated_i8__VeriFast_wrapper|pub(super) unsafe fn repeated_i8__VeriFast_wrapper<A: Allocator>(elem: i8, n: usize, alloc: A) -> Vec<i8, A>
verified/vec/spec_from_elem.rs|repeated_unit__VeriFast_wrapper|pub(super) unsafe fn repeated_unit__VeriFast_wrapper<A: Allocator>(n: usize, alloc: A) -> Vec<(), A>
verified/vec/spec_from_iter.rs|collect_into_vec__VeriFast_wrapper|                let n = super::into_iter::iter_len__VeriFast_wrapper(&*it);
verified/vec/spec_from_iter.rs|collect_into_vec__VeriFast_wrapper|                super::shift_left__VeriFast_wrapper::<T, crate::alloc::Global>(src, dst, n);
verified/vec/spec_from_iter.rs|collect_into_vec__VeriFast_wrapper|            let len = super::into_iter::iter_len__VeriFast_wrapper(&*it);
verified/vec/spec_from_iter.rs|collect_into_vec__VeriFast_wrapper|        let remaining = unsafe { super::into_iter::iter_len__VeriFast_wrapper(&input) };
verified/vec/spec_from_iter.rs|collect_into_vec__VeriFast_wrapper|    let has_advanced = super::into_iter::pointer_ne__VeriFast_wrapper(input.buf.as_ptr(), input.ptr.as_ptr());
verified/vec/spec_from_iter.rs|collect_into_vec__VeriFast_wrapper|    unsafe { super::spec_extend::append_into_iter__VeriFast_wrapper(&mut vec, input) };
verified/vec/spec_from_iter.rs|collect_into_vec__VeriFast_wrapper|pub(super) unsafe fn collect_into_vec__VeriFast_wrapper<T>(iterator: IntoIter<T>) -> Vec<T>
verified/vec/spec_from_iter.rs|from_iter|        unsafe { collect_into_vec__VeriFast_wrapper(iterator) }
verified/vec/spec_from_iter_nested.rs|from_iter|                    super::saturating_add_one__VeriFast_wrapper(lower),
verified/vec/spec_from_iter_nested.rs|from_iter|                let lower = unsafe { super::size_hint_lower__VeriFast_wrapper(&iterator) };
verified/vec/spec_from_iter_nested.rs|from_iter|                unsafe { initialize_first__VeriFast_wrapper(Vec::with_capacity(initial_capacity), element) }
verified/vec/spec_from_iter_nested.rs|from_iter|        super::spec_extend::extend_default__VeriFast_wrapper(&mut vector, iterator);
verified/vec/spec_from_iter_nested.rs|initialize_first__VeriFast_wrapper|unsafe fn initialize_first__VeriFast_wrapper<T, A: crate::alloc::Allocator>(
SITES
}
