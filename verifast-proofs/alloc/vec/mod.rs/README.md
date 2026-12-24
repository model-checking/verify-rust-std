# Challenge 23 Vec verification

Step 1D checks 48 real Rust bodies with both stock tools and four ghost lemmas with VeriFast. The negative suite rejects eleven distinct faults in twelve runs, including independent VeriFast and native rejections of the same `retain_mut` mutation.

## Running the suites

From the repository root, run (ensure the pinned VeriFast `26.10` toolchain is installed in `${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-26.10`, which `check-verifast-proofs.sh` initializes automatically on first run):

```bash
bash verifast-proofs/alloc/vec/mod.rs/verify.sh
bash verifast-proofs/check-verifast-proofs.sh
bash verifast-proofs/check-verifast-proofs-negative.sh
```

On x86-64 Linux, both Vec refinement stages print `No refinement errors found`. VeriFast prints `0 errors found (2865 statements verified) (target: x86_64-unknown-linux-gnu (LP64))`. The positive script checks each required body against both transcripts. Both repository entries exit 0.

Set `VF_KEEP_TMP=1` to retain both native transcripts (`directives.rc` and `verified.rc`), `verified.vf`, `assumptions.actual`, `wrappers.actual` and the actual staged crates. The positive script prints each confirmed body and lemma and each missing marker. Both suites are registered in the repository's patch script.

The Bash staging code in `suite.sh` compares the three annotated source files (`raw_vec/mod.rs`, `vec/mod.rs`, `vec/set_len_on_drop.rs`) byte for byte with the working tree using `diff -u`. It copies the stock VeriFast 26.10 Vec example's *original* alloc support into a temporary directory, substitutes Rust version `1.100.0`, copies the four unannotated sibling `vec` submodules (`drain.rs`, `extract_if.rs`, `into_iter.rs`, `spec_extend_with.rs`) directly from `library/alloc/src/`, overlays the snapshots and compiles the two identity safety attributes with `nightly-2026-09-25`. The smoke executable links this copy of alloc and exercises a growing push, reserve, fitting deallocation, split and swap removal. The negative suite shares the positive suite's snapshots and runs all negative fixtures inline.

Native refinement compares `original` with `with-directives` using `--ignore-directives`, then `with-directives` with `verified`. Both stages accept the Chapter 19 RawVec directives and the verified match expansion of `layout_array`. VeriFast runs with `-skip_specless_fns -ignore_unwind_paths -allow_dead_code -allow_assume -verbose 1`. The guarantees cover normal returns with panic abort. Each required Rust body needs a VeriFast `Verifying function` record and an exact native `Checking function body` record. The suite also requires native inlining records inside `append`, `clear`, `retain_mut`, `dedup_by`, `dedup_tail`, `reserve`, `Drop::drop` and `extend_desugared`.

## Confirmed targets

| Scope | Required declarations with passing records |
| --- | --- |
| RawVec module | `layout_array`, `new_cap`, `handle_error` |
| `RawVec<T, A>` | `from_raw_parts_in`, `from_nonnull_in`, `ptr`, `capacity`, `allocator`, `try_reserve`, `grow_one`, `shrink_to_fit`, `Drop::drop` |
| `RawVecInner<A>` | `allocator`, `current_memory`, `finish_grow`, `grow_amortized`, `try_reserve`, `grow_one`, `shrink_to_fit`, `shrink`, `shrink_unchecked`, `deallocate` |
| `Vec<T>` | `from_raw_parts`, `from_parts` |
| `Vec<T, A>` | `from_raw_parts_in`, `from_parts_in`, `into_raw_parts_with_allocator`, `allocator`, `len`, `capacity`, `as_ptr`, `as_mut_ptr`, `set_len`, `truncate`, `clear`, `reserve`, `shrink_to_fit`, `pop`, `append_elements_unreserved`, `append_elements`, `append`, `retain_mut`, `dedup_by`, `dedup_tail`, `extend_desugared`, `Drop::drop` |
| `SetLenOnDrop` | `new`, `current_len` |
| Ghost lemmas | `raw_vec::RawVecInner_own_mono`, `raw_vec::RawVec_own_mono`, `vec::Vec_own_mono`, `vec::own_from_fitting_parts` |

Standard Vec ownership gives RawVec the allocation token indexed by `Layout::array::<T>(cap)`. `into_raw_buffer` and `from_raw_buffer` transfer that token, preserve the initialized prefix, and account for uninitialized slots through the logical capacity. A shared Vec borrows the length field and RawVec metadata separately so the allocator can implement interior mutability. `allocator` and `into_raw_parts_with_allocator` preserve the allocator, pointer, length and capacity.

`fitting_parts_storage` checks the requested and actual byte bounds. The constructor witness uses three initialized bytes, eight requested bytes, sixteen available bytes and capacity twelve. `own_from_fitting_parts` requires a separate twelve-byte deallocation token. A second control supplies the eight-byte token and is rejected. On conversion the proof relinquishes the spare bytes beyond the logical capacity. The native `smoke.rs` allocator checks fitting deallocation at run time. The planned Step 2 `OverAlloc` harness will check that case with Kani.

`truncate`, `clear` and Vec `Drop::drop` consume the initialized elements via generic slice drop glue. The destructor passes the complete buffer to the directly checked `RawVec::drop` and `RawVecInner::deallocate`. `Vec::shrink_to_fit` preserves the element count and obtains logical capacity `len` for nonzero-sized elements and `usize::MAX` for zero-sized elements.

`Vec::reserve` uses the audited normal-return contract of the infallible raw call. `RawVec::try_reserve` establishes old-prefix preservation and enough capacity on its success arm. `append_elements` reserves space, verifies the copy through the real `append_elements_unreserved` and transfers ownership to the extended prefix. `append` borrows the source for its raw slice, transfers each element's ownership through `append_elements`, and calls `set_len(0)` on the source. The destination length becomes the sum of the old lengths. The source keeps its buffer and allocator, including for empty and zero-sized inputs.

`extend_desugared` opens the `Option<T>` from the actual `Iterator::next` call, borrows the iterator for its size hint, and publishes each new slot only after writing it. Both the iterator and Vec ownership are restored at each loop iteration.

`retain_mut` carries ownership of the kept prefix, the writable gap and the unchecked suffix across its compaction loop. Each callback gets the current element and returns ownership of its updated value. The proof transfers that ownership once on a move. At normal exit the Vec owns exactly the initialized prefix before the guard is forgotten. Two checked join lemmas specify logical lengths so the proof also covers zero-sized elements. A focused run checks 181 statements. `dedup_by` scans adjacent elements and passes the checked `1 <= first_duplicate < len` precondition to `dedup_tail`. The tail proof gives the callback both distinct logical elements, restores each updated value and commits the compacted length. The focused proofs check 79 and 151 statements, respectively.

## Trust boundary

Both entries audit the actual staged crate before running VeriFast. The equality allowlist includes each source path, enclosing declaration and exact statement. A separate check anchors the growth equality to the returned allocation in the success arm of the real `self.alloc.grow`. Qualified intrinsic and Kani calls are compared with the original staged sources. The audit scans the suite directories and staged support for false assumptions and Python files.

| Declaration | Audited statement |
| --- | --- |
| `raw_vec::cap_upcast_preserves_value` | `assume(UsizeNoHighBit::as_inner(upcast(c)) == c.as_inner());` |
| `raw_vec::subtype_layout` | `assume(std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>());` |
| `raw_vec::RawVecInner::finish_grow` | `assume(take(allocLayout.size(), bytes) == before);` |
| `vec::upcast_prefix` | `assume(vals__of_u8s_::<T1>(bs, 1) == [some(w)]);` |
| `vec::Vec_own_mono` | `assume(widened.len == v.len);` |

The separate `assume_correct` inventory checks the following thirteen entries with `diff -u`. It checks names, paths and wrapper bodies across the staged files, including `collections` and `boxed`. It also compares every bridge signature, precondition, postcondition, body and call site against an exact allowlist.

| Staged declaration | Contract trusted |
| --- | --- |
| `vec/mod.rs` · `vec_as_slice_raw__VeriFast_wrapper` | One `v.as_slice()` returns a `*const [T]` with the stored address and length. The caller retains the source Vec and its fraction of the metadata permission. Only `Vec::append` calls this bridge. The slice expression stays inside the `append_elements` argument so native refinement sees the original order of the two receiver borrows. |
| `vec/mod.rs` · `vec_as_mut_slice_raw__VeriFast_wrapper` | The only executable line is `v.as_mut_slice()`. The raw slice has the Vec's stored pointer and length. The caller retains Vec ownership. Native refinement expands this operation inside `clear`. |
| `vec/mod.rs` · `apply_filter__VeriFast_wrapper` | One `FnMut::call_mut`. The caller transfers the callback state and element ownership. Both return, possibly updated. Used at the two predicate calls in `retain_mut`. |
| `vec/mod.rs` · `same_bucket__VeriFast_wrapper` | One two-argument `FnMut::call_mut` in each of `dedup_by` and `dedup_tail`. Both mutable elements and the closure state return with ownership. The native checker inlines the bridge after the same two reborrows rustc inserts at each original argument. |
| `vec/mod.rs` · `vec_get_unchecked_mut__VeriFast_wrapper` | One `get_unchecked_mut` with a live Vec and an index below its length. It returns the address. The caller opens the Vec to obtain the element permissions. |
| `vec/mod.rs` · `unlikely__VeriFast_wrapper` | One `hint::unlikely` returns its input boolean. |
| `vec/mod.rs` · `forget_guard__VeriFast_wrapper` | One `mem::forget` consumes the local guard and preserves the thread token. Its only allowed calls forget `g` in `retain_mut` or `gap` in `dedup_tail` after the Vec owns its initialized prefix. |
| `vec/mod.rs` · `drop_in_place_slice__VeriFast_wrapper` | One `s.drop_in_place()` forwards the stock slice-drop contract. The caller supplies the slice contents and element ownership, then receives the writable storage. Native refinement checks this method call and its return value inside Vec's destructor. |
| `vec/mod.rs` · `raw_vec_reserve__VeriFast_wrapper` | One `buf.reserve(len, additional)` carries the success arm of the directly verified `RawVec::try_reserve`. The audit pins that arm and each bridge contract with `diff -u`. The real `handle_error` has a diverging error path. |
| `vec/mod.rs` · `size_hint_lower__VeriFast_wrapper` | One `it.size_hint().0` uses a shared iterator borrow. The result is a `usize`. The proof permits interior mutation and makes no claim about the number of future items. |
| `vec/mod.rs` · `saturating_add_one__VeriFast_wrapper` | One `n.saturating_add(1)` returns the smaller of `n + 1` and `usize::MAX`. Native refinement inlines both iterator-loop bridges inside `extend_desugared`. |
| `collections/mod.rs` · `TryReserveError::kind` | A read returns an owned error kind. The support body is `self.kind.clone()`. Direct verification reached the missing RustBelt shared-ownership representation for the enum. The contract preserves the receiver and exposes an owned result for error dispatch. |
| `alloc.rs` · `handle_alloc_error` | The stock function with return type `!` diverges on an owned layout. Direct verification reaches `Todo: Functions as operand in rvalues are not supported yet` at intrinsic dispatch. |

The two support specs inlined by `suite.sh` insert only annotations on the stock original bodies in the temporary crate, and `audit_wrappers` pins both contracts and bodies via `diff -u`. Native refinement checks both underlying Rust bodies. `boxed` contributes zero trusted entries. Real Vec and RawVec methods carry zero trusted markers.

## Step 2 assignments from the review

- `as_slice` and `as_mut_slice` construct raw fat pointers. Their real bodies with contracts reach `Failure("Todo: AggregateKind::RawPtr")` in VeriFast and `Failure("Aggregate::RawPtr not supported")` in native refinement. These two and their callers `deref` and `deref_mut` are assigned to unbounded Kani.
- Annotating a bridge inside `RawVecInner::reserve` makes the frontend insert a ghost command between the signature and opening brace. Rustc reports “expected one of `->`, `where`, or `{`, found keyword `crate`”. Hoisting the cold body makes the native checker compare `RawVecInner::<A>::reserve::do_reserve_and_handle` with a different module-level function item and reject the call. The bodies of `RawVecInner::reserve` and `RawVec::reserve` retain their Step 2 assignment. Step 1C verifies the public `Vec::reserve` body using the audited raw call.
- `Vec::retain` passes its capturing closure to `retain_mut`. Stock VeriFast reports `Function calls that pass closures are not yet supported`. Native refinement reports `Failure("No such type parameter: T")` in `retain::{closure#0}`. This entry follows the approved Kani fallback. Step 2 will run Kani.

### Six Step 1C transfers to unbounded Kani

| Target | Stock 26.10 observation |
| --- | --- |
| `Vec::leak` | Native refinement reaches the real `where A: 'a` and prints `Fatal error: exception Failure("Clause kind not supported")`. Removing only that bound on both diagnostic copies makes refinement succeed. |
| `Vec::push_within_capacity` | After the slot write, the returned exclusive reference needs `lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))`. VeriFast reports `Assertion might not hold` at that obligation. |
| `Vec::spare_capacity_mut` | The constructed spare slice needs `lifetime_inclusion(lft_of('a_typeid), get_std::alloc::alloc_id_t_lft(id))`. VeriFast reports `Assertion might not hold`. |
| `Vec::split_at_spare_mut_with_len`, `Vec::split_at_spare_mut` | The first calls the raw-pointer helper and reports `No such function: std::ptr::mut_ptr::<impl *mut T>::cast_uninit`. Substituting `cast::<MaybeUninit<T>>()` produces different native `FnDef` constants. The second delegates to the first. |
| Owned `IntoIterator::into_iter` | The production `Self::IntoIter` return emits `Owner assertion function error: Expressing ownership of alias types is not yet supported`. |

### Step 1D transfers to unbounded Kani

Step 2 covers these methods with the real callees, zero stubs and zero unwind bounds.

| Target | Stock 26.10 observation |
| --- | --- |
| `Vec::push_mut` | Native refinement accepts the real growth, write and reference return with an explicit receiver lifetime. VeriFast reports `Cannot prove lifetime_inclusion(lft_of('a_typeid), get_std::alloc::alloc_id_t_lft(id)) <==> true` when returning the mutable element reference. Adding `A: 'a` to the verified signature makes native refinement report `Failure("The two functions have a different number of clauses")`. |
| `Vec::push` | The real body calls `self.push_mut(value)`. With that callee specless, VeriFast reports `No such function: vec::Vec::<T, A>::push_mut`. |
| `Vec::into_boxed_slice`, `RawVec::into_box`, `Box<[MaybeUninit<T>], A>::assume_init` | At `buf.into_box(len)` VeriFast reports `No such function: raw_vec::RawVec::<T, A>::into_box`. Checking the underlying `Box::from_raw_in` reaches `Unique::new_unchecked(raw)` and reports `Type argument T for type parameter T must implement trait Sized`. The stock declaration at `bin/rust/std/lib.rsspec:737` belongs to `impl<T> Unique<T>` (line 725). The slice pointee in this conversion is unsized. |

### Reproducing the leak diagnostic

The following diagnostic reproduces the native `leak` failure from the repository root. It changes only a temporary verified copy.

```bash
(
    set -euo pipefail
    source verifast-proofs/alloc/vec/mod.rs/suite.sh
    stage_vec
    awk '
        /pub fn leak</ {target=1}
        target && $0 == "    {" {
            print "    //@ req thread_token(currentThread) &*& Vec_own::<T, A>(currentThread, self);"
            print "    //@ ens thread_token(currentThread) &*& full_borrow(\047a, slice_full_borrow_content::<T>(currentThread, result));"
            target=0; inserted++
        }
        {print}
        END {if (inserted != 1) exit 1}
    ' verified/vec/mod.rs > annotated
    mv annotated verified/vec/mod.rs
    if run_refinement with-directives/lib.rs verified/lib.rs > leak.rc 2>&1; then
        echo 'Unexpected acceptance of the leak contract' >&2
        exit 1
    fi
    require_log leak.rc 'Checking function body vec::Vec::<T, A>::leak'
    grep -Fx 'Fatal error: exception Failure("Clause kind not supported")' leak.rc
)
```

## Negative controls and mutations

| Fault | Control and rejection |
| --- | --- |
| Fitting layout | With eight requested and sixteen available, twelve passes. Capacities seven and seventeen each fail the corresponding bound. At capacity twelve, supplying only an eight-byte release token fails at the exact-layout requirement. |
| Uninitialized length | Publishing an initialized byte passes. Publishing uninitialized storage through the same real `set_len` contract lacks the element permission. |
| Slice destruction | Omitting the real `truncate` drop leaks slice ownership. Omitting the length update fails to restore Vec storage. |
| Retain ownership | Publishing `g.original_len` in place of `g.write` can expose removed elements. VeriFast checks the unmodified `retain_mut`, then rejects restoring an initialized array of the old length. Native refinement independently rejects the changed operand. |
| Dedup precondition | Removing `1 <= first_duplicate` from the real `dedup_tail` contract admits index zero. VeriFast rejects the loop invariant needed for the previous retained element with `Cannot prove 1 <= first_duplicate`. |
| Shared borrow | A live shared slice allows reading a byte. A store through the same raw address lacks exclusive write permission. |
| Length guard | The explicit-lifetime `SetLenOnDrop::drop` control passes. Removing the store gives `Cannot prove old == n`. The positive crate retains the original elided impl header. |
| Production-body refinement | Replacing `self.len = new_len` with zero gives unequal MIR values in the real `Vec::set_len`. |

## Attribution

The Rust snapshots use the repository's MIT or Apache-2.0 terms. Staged support and RustBelt interfaces come from the stock VeriFast 26.10 safe-abstraction example. The raw ownership and borrowing code, shrink and allocator access proofs, and raw directives adapt the repository's Chapter 19 proof. Vec predicates, bridge contracts, method annotations and mutation harnesses were developed for this suite. [Chapter 19 RawVec](../../raw_vec/mod.rs/README.md) · [VeriFast MIT notice](LICENSE-VeriFast) · [Repository MIT license](../../../../LICENSE-MIT) · [Repository Apache-2.0 license](../../../../LICENSE-APACHE)
