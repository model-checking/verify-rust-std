# Challenge 24 Vec Part 2

This suite covers Steps 1A and 1B. VeriFast checks 20 of the 22 Challenge 24
targets (including the polymorphic `IntoIter::drop` body via `drop_with_guard`
and `IntoIterDropGuard::drop`), and the negative suite checks 22 negative cases. The
target table lists the two remaining Step 2 Kani-primary targets (`next_chunk`,
`try_fold`) alongside Kani's complementary coverage of `IntoIter::drop`.

`IntoIter::as_slice` shares the remaining initialized elements for the
returned slice's lifetime. `IntoIter::as_mut_slice` lends that range
exclusively and restores the iterator with the returned elements, its
original allocation, and its spare ranges when the borrow ends.

This suite stages the `alloc` crate for stock VeriFast 26.10 and
`nightly-2026-09-25`. Run it from the repository root.

```sh
bash verifast-proofs/alloc/vec/into_iter.rs/verify.sh
bash verifast-proofs/alloc/vec/into_iter.rs-negative/verify.sh
```

Set `VF_KEEP_TMP=1` to keep the staged crate and transcripts. The default
toolchain root is `$HOME/.verifast/toolchains`. Set `VFTOOLCHAINS` to use
another root.

## Source layout

- `original/` contains nine byte-for-byte snapshots from
  `library/alloc/src/`. Staging checks each with `diff -u`.
- `with-directives/` contains the RawVec directives and the Rust bridges
  checked by `audit_into_iter_bridge`. The IntoIter bridge applies the
  thin-pointer comparisons, resolves the selected `Self::Item` projections, and
  lifts `IntoIter::drop`'s nested `DropGuard` into `IntoIterDropGuard<'a, T, A>`
  and `drop_with_guard<'a, T, A>` (using `*mut IntoIter<T, A>` + `PhantomData<&'a ()>`
  so `dealloc_only()` does not have to re-establish `IntoIter_own` on a live
  `&'a mut IntoIter<T, A>` after freeing the buffer and dropping `alloc`).
  Stock VeriFast 26.10 erases `ManuallyDrop<A>` to `A` in `Drop::drop`'s
  auto-generated prototype, so the 1-line `<IntoIter<T, A> as Drop>::drop`
  wrapper delegates to the verified polymorphic `drop_with_guard` body.
  The SpecExtend bridge gives the iterator and the shared slice explicit
  locals. The SpecFromIter bridge exposes the pointer comparison, relocation
  arguments, and call to the IntoIter specialization. The ExtractIf bridge
  names the iterator and destructor lifetimes and spells out the
  `FnMut::call_mut` desugaring in a verified helper. Its zero-sized marker
  has explicit `Send` and `Sync` bounds matching the auto traits of the
  original fields. The RawVec pointer bridge writes the thin pointer cast
  directly so the focused check can use the stock unwind contract of
  `NonNull::as_ptr`. Both trees are type-checked and the diffs are locked.
  [Rust pointer cast implementation](../../../../library/core/src/ptr/non_null.rs#L558-L561)
- `verified/` contains the proofs and their runtime equivalents. Staging
  uses stock alloc sources with `CURRENT_RUSTC_VERSION` set to `1.100.0`.
  It copies the two current passthrough sources before applying the overlays.
- `update.sh` prepares three-way merges against the current Rust sources.
  A merge conflict leaves the suite snapshots untouched. Changes to the
  audited bridge require an explicit review of the expected diff.

The refinement checker compares the two staged edges. The first edge
uses the audited diffs and both rustc checks for the Rust bridges where
stock refinement rejects the borrow or pointer lowering. The second edge
checks the bridged bodies with native refinement.

`RawVecInner::reserve` uses the existing cold helper. Staging extracts
that function from the original source into a Rust `include!` expression
and inserts its contract. The function keeps its original definition path.
This lets VeriFast read the local function's contract and lets the native
checker compare both Rust bodies.

The main verifier run uses panic-abort semantics. The focused checks set
`-Cpanic=unwind` and check `forget_allocation_drop_remaining`, `dealloc_only`,
`forget_remaining_elements_and_dealloc`, `ExtractIf::next`, and
`IntoIter::fold` (plus the callback adapter and pointer getters). The first
check's caller supplies a fraction of the old allocation's lifetime token.
The proof checks that `cap`, `buf`, `ptr`, and `end` describe an empty
iterator before the actual slice drop. Both exits return the detached
allocation and the slice storage after the drop glue consumes the
elements' ownership. Staging uses an unsafe declaration for this
explicit caller contract and checks the same runtime body with native
refinement.

`IntoIter::fold` is verified under strict `-Cpanic=unwind` for arbitrary
`T: Drop`, `A: Allocator`, and panicking callbacks `F: FnMut(B, T) -> B` on
both ZST and non-ZST branches, preserving the `mut self` parameter drop order
and proving that `self.ptr` / `self.end` is advanced before `f(accum, tmp)` so
unwinding never double-drops the moved element. In `stage_unwind`, `if T::IS_ZST`
is lowered to `if core::mem::size_of::<T>() == 0` in both the verified and
native-base trees to avoid stock VeriFast 26.10's associated-const unwind bug.
After independently verifying `dealloc_only` and
`forget_remaining_elements_and_dealloc` under full `-Cpanic=unwind`, `fold`'s
focused check treats post-loop `forget_remaining_elements_and_dealloc` as
non-unwinding (`on_unwind_ens false`), grounded in `core::alloc::Allocator`'s
no-unwind requirement for deallocation and allocator drops
(`library/core/src/alloc/mod.rs:212-215`) and avoiding VeriFast 26.10's
mis-lowering of double-panic `UnwindAction::Terminate` aborts as normal unwind
returns. The negative test `fold_advance_after_callback` verifies that moving
`self.ptr` advancement after `f(accum, tmp)` fails strict unwind verification.

`ExtractIf::next` lends exactly the current element to the predicate.
The callback frame records the retained prefix, holes, and unvisited tail,
along with the cursor before the call. On unwind the frame must match
the actual cursor. The recovery proof ends the element loan, reinstates
the possibly edited slot in the unchecked suffix, and restores the
iterator's ownership for `Drop`. The constructor's explicit allocator
lifetime premise reflects the implied bound of its mutable Vec reference.
The verification snapshot declares the constructor unsafe so VeriFast can
check this premise at its callers.
The strict run also checks the callback adapter and the three pointer
getters used by `next`.

The default collector calls the default SpecExtend implementation and its
`Vec::extend_desugared` and amortized reservation path. Its generic
first-element helper proves the write ahead of the length update. The
IntoIter collector reuses an untouched allocation, shifts the remaining
elements when reusing an advanced allocation, or appends them into a new
vector. The i8, u8, and unit specializations use the actual RawVec
allocation and Vec length update paths. The signed and unsigned byte
specializations also cover the zeroed allocation path.

The smoke client is staged separately. Its IntoIter and ExtractIf calls
are placed in their defining modules to resolve the specialized contracts. The
underreporting fixture yields 17 bytes with `(0, None)` as the size hint.
The IntoIter fixtures have measured capacities and cursor positions so
the reuse, overlapping shift, non-overlapping shift, and fallback paths
are reachable. The ExtractIf fixture removes the first element, keeps the
second while filling the hole, removes the third, and drops the iterator
and the recovered Vec.

## Trust boundary

The audit pins each assumption, the complete staged `alloc-intrinsics.rsspec`,
and the trusted wrapper bodies and contracts. It also pins wrapper call sites
and the Rust bridge diffs.

| Proof site | Trusted premise |
| --- | --- |
| `raw_vec/mod.rs` | The existing capacity upcast, grow-prefix preservation, and subtype layout equations remain pinned in `audit_assumptions`. |
| `vec/mod.rs` | The approved Ch23 equations are in `Vec_len_upcast` and `upcast_prefix`. |
| `IntoIter_share_full` and `IntoIter::as_mut_slice` | A well-formed `&'a IntoIter<T, A>` or `&'a mut IntoIter<T, A>` requires `T: 'a` and `A: 'a`. The checked helper `share_into_iter` takes both bounds explicitly without `assume`; `IntoIter_share_full` keeps the one-line bridge required by stock VeriFast 26.10's fixed generated prototype (matching `tests/rust/safe_abstraction/vec/verified/vec/mod.rs:855`), and `as_mut_slice` records the same implicit reference bound. |
| `full_borrow_slice_at_lft_to_full_borrow` | This staged trusted lemma is the `[T]` version of stock `bin/rust/rust_belt/points_to_at_lifetime.rsspec:42` (`full_borrow_at_lft_to_full_borrow<T>`). It lifts the full borrow of the initialized elements and their ownership to a full borrow of the same slice. The borrow lifetime must be contained in the allocation lifetime. |
| `usize::unchecked_sub` and `Ord::min` on `usize` | The staged specifications give exact arithmetic results. Subtraction requires the subtrahend to be at most its receiver. |
| `bounded_extract_range__VeriFast_wrapper` | A successful slice range conversion satisfies `start <= end <= old_len`. The wrapper passes `..old_len` to `slice::range`. [Rust source](../../../../library/core/src/slice/index.rs#L853-L904) |
| `trivial_clone_source__VeriFast_wrapper` and `copy_append_elements__VeriFast_wrapper` | Only the `T: TrivialClone` slice iterator projection supplies the shared source witness. The copy operates at the real `ptr::copy_nonoverlapping` call after reservation. A borrowed source retains its lifetime token and shared borrow and the destination receives initialized element ownership. The move case uses the stock copy footprint and transfers the supplied element ownership. The audit locks the source predicate, both wrapper contracts, and their call sites. [Rust source](../../../../library/core/src/clone.rs#L270-L289) |
| `ch24_initialized_i8_bytes` and `i8_byte__VeriFast_wrapper` | Every initialized byte represents a valid signed byte. The decoded value is the byte itself up to 127 and the byte minus 256 thereafter. The `i8 as u8` wrapper preserves that byte representation. [Rust integer types](https://doc.rust-lang.org/reference/types/numeric.html#integer-types), [Rust numeric casts](https://doc.rust-lang.org/reference/expressions/operator-expr.html#numeric-cast) |
| `ch24_initialized_unit_bytes` | Unit has one inhabited value and zero size. A zero-byte region represents any logical count of initialized unit values. [Rust tuple layout](https://doc.rust-lang.org/reference/type-layout.html#tuple-layout) |
| `ch24_close_mut_ref_tuple` | The single owned `&'a mut T` becomes the sole field of the owned `(&'a mut T,)` tuple passed to stock `FnMut::call_mut`. The lemma consumes the reference ownership and preserves its lifetime. [Rust tuple expressions](https://doc.rust-lang.org/reference/expressions/tuple-expr.html), [Rust FnMut definition](../../../../library/core/src/ops/function.rs#L143-L167) |
| `ExactSizeIterator::len`, pointer operations and slice projection | The wrapper audit locks length, pointer address and equality, nonnull reads and offsets, wrapping offsets, dangling alignment, raw slice construction, and `ManuallyDrop::take`. Each wrapper carries the preconditions in `audit_wrappers`. |
| Iterator callbacks and result constructors | The existing wrapper contracts cover owned callback arguments and result, an unrestricted lower size hint, saturating increment, and exact result variants for advance and size hint. |
| Vec handoff, slice drop, and allocation errors | The audit locks the `ManuallyDrop<Vec>` field projections, slice drop glue, the stock `TryReserveError::kind` and `handle_alloc_error` specifications, and their call sites. |
| Staging | The stock alloc crate, the identity safety-attribute proc macro, and the locked source bridges are verification inputs. The extracted cold reservation helper retains its Rust definition path. |

## Challenge targets

| # | Rust body | Coverage |
| --- | --- | --- |
| 1 | `IntoIter::as_slice` | VeriFast |
| 2 | `IntoIter::as_mut_slice` | VeriFast |
| 3 | `IntoIter::forget_allocation_drop_remaining` | VeriFast and focused unwind |
| 4 | `IntoIter::into_vecdeque` | VeriFast |
| 5 | `IntoIter::next` | VeriFast |
| 6 | `IntoIter::size_hint` | VeriFast |
| 7 | `IntoIter::advance_by` | VeriFast |
| 8 | `IntoIter::next_chunk` | Step 2 Kani |
| 9 | `IntoIter::fold` | VeriFast and focused unwind |
| 10 | `IntoIter::try_fold` | Step 2 Kani |
| 11 | `IntoIter::__iterator_get_unchecked` | VeriFast |
| 12 | `IntoIter::next_back` | VeriFast |
| 13 | `IntoIter::advance_back_by` | VeriFast |
| 14 | `IntoIter::drop` | VeriFast (`drop_with_guard`, `IntoIterDropGuard::drop`, `as_raw_mut_slice`, `dealloc_only` + unwind) and Step 2 Kani |
| 15 | `ExtractIf::next` | VeriFast and focused unwind |
| 16 | `SpecExtend<T, IntoIter<T, A2>>::spec_extend` | VeriFast with panic-abort |
| 17 | `SpecExtend<&T, slice::Iter<T>>::spec_extend` | VeriFast |
| 18 | `SpecFromElem::from_elem` for `i8` | VeriFast |
| 19 | `SpecFromElem::from_elem` for `u8` | VeriFast |
| 20 | `SpecFromElem::from_elem` for `()` | VeriFast |
| 21 | `SpecFromIter<T, IntoIter<T>>::from_iter` | VeriFast |
| 22 | `SpecFromIterNested<T, I>::from_iter` default | VeriFast |

The `require_targets` list checks the Rust bodies and native refinement
for the verified targets and support. The negative suite stages mutations
in a temporary crate. It requires successful Rust compilation before
checking the selected proof, unwind path, refinement, or audit failure.
The two ExtractIf mutations fail at the copy destination and the unwind
postcondition, respectively.

The strict unwind probe for `SpecExtend<IntoIter>` reports a missing
`thread_token(_t)` at the specialized method's call into the append
proof. Its panic-abort check passes through the real reservation chain.

`ExtractIf::new` and `ExtractIf::drop` use the same four-segment ownership
model. The constructor makes the vector empty while the iterator owns the
retained prefix, the holes, the unchecked suffix, and spare capacity. Drop
compacts the unchecked suffix across the holes and restores the vector's
length before returning its mutable borrow.
