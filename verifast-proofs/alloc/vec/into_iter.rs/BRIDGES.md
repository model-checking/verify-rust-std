# Source correspondence — what is machine-checked and what is audited

Chain used by the repository's VeriFast CI: `library/…` ⇄ `original/` (byte diff) → `with-directives/` (refinement, directives ignored) → `verified/` (refinement).
Tool: stock `refinement-checker` from VeriFast 26.10 (sha256 b049c8d1…). Stage: P3 (`CH24_STOCK_P3_stage.tgz`). Library: main f94155e.

| link | status | evidence |
|---|---|---|
| `library/alloc/src` = `original/` | **machine-checked** | 9 staged sources byte-identical (`cmp`) |
| `with-directives/` → `verified/` (edge 2) | **machine-checked, whole crate** | exit 0, "No refinement errors found"; 2042 bodies identical, 406 differing bodies checked |
| `original/` → `with-directives/` (edge 1) | **machine-checked except 10 audited bridges** | as staged: stops at the first bridge. With the 10 bridges reverted in a scratch copy: exit 0, 2140 identical, 306 checked — so the list below is complete |

## The 10 audited bridges (edge 1). All inherited from PR #599 (v3risec); none added by this work.

| # | function | original → with-directives | checker result | targets relying on it |
|---|---|---|---|---|
| B1 | `RawVecInner::ptr` | `self.non_null::<T>().as_ptr()` → `self.ptr.as_ptr() as *mut T` | "Command kinds do not match" | support (not a target) |
| B2 | `ExtractIf` struct, `new`, `next` | extra `PhantomData` field, explicit `Send`/`Sync` impls, predicate call through `call_extract_pred__VeriFast_wrapper`, named lifetimes | fails | 15 |
| B3 | `IntoIter::next` | `self.ptr == non_null!(self.end, T)` → `self.ptr.as_ptr() == self.end.cast_mut()` | fails | 5 |
| B4 | `IntoIter::next_back` | same comparison rewrite | fails | 12 |
| B5 | `IntoIter::size_hint` | `non_null!(self.end, T).offset_from_unsigned(self.ptr)` → `self.end.offset_from_unsigned(self.ptr.as_ptr())` | fails | 6 |
| B6 | `IntoIter::fold` | `Self::Item` → `T` in the signature | checker aborts: `Failure("TODO: Alias")` | 9 |
| B7 | `Drop for IntoIter` | nested `DropGuard` → lifted `IntoIterDropGuard` + `drop_with_guard` | fails | 14 (not checked on stock) |
| B8 | `SpecExtend<T, IntoIter>::spec_extend` | body moved into `append_into_iter__VeriFast_wrapper` | fails | 16 |
| B9 | `SpecExtend<&T, slice::Iter>::spec_extend` | slice taken through a helper | "bor_kinds do not match" | 17 |
| B10 | `SpecFromIter<T, IntoIter<T>>::from_iter` | restructured body | fails | 21 |

Status of each bridge: **audited by reading the diff, not machine-checked**. None is declared equivalent here. B6 and B9 fail on checker limitations (alias types, borrow kinds), which says nothing either way about the code.

## Per-target class (19 bodies checked on stock)

| class | targets |
|---|---|
| both edges machine-checked (11) | 1 as_slice, 2 as_mut_slice, 3 forget_allocation_drop_remaining, 4 into_vecdeque, 7 advance_by, 11 `__iterator_get_unchecked`, 13 advance_back_by, 18–20 from_elem i8/u8/(), 22 from_iter (default) |
| edge 2 machine-checked, edge 1 through an audited bridge (8) | 5 next (B3), 6 size_hint (B5), 9 fold (B6), 12 next_back (B4), 15 ExtractIf::next (B2), 16 (B8), 17 (B9), 21 (B10) |
| not checked on stock (3) | 8 next_chunk, 10 try_fold (verified copy = original text, no spec), 14 Drop::drop (bridged body passes edge 2, no spec) |

## What changed in this pass to get edge 2 green (all in the `verified/` copy)

| site | change | why |
|---|---|---|
| `as_raw_mut_slice`, `advance_by`, `advance_back_by` | `mut self: &'a mut Self` → `self: &'a mut Self` (the original binding); 9 ghost lines (`precreate_ref` / `init_ref_readonly` / `end_ref_readonly`) removed; tuple call `iter_len_mut__VeriFast_wrapper((&self,))` kept | the checker models `&local` only for non-mutable locals |
| `iter_len_mut__VeriFast_wrapper` (assumed wrapper) | `ref_initialized(iter.0)` removed from `req` and `ens` | with a non-mutable binding VeriFast treats `&self` as a plain address-of; no reference-creation token exists. **Contract change on an assumed function — see TRUST_LEDGER T-LEN** |
| `next_chunk`, `try_fold` | verified copy restored to the original text, no spec | no proof on stock; a differing `try_fold` body aborts the checker (`TODO: Alias`) |
| target 22 `from_iter` (default) | forwarding wrapper `finish_from_iter__VeriFast_wrapper` removed; original `extend(&mut vector, iterator)` shape + `close_points_to(&vector.buf)` / `open_points_to(&vector)` | "Command kinds do not match" (value moved into a wrapper) |
| target 21 helper `collect_into_vec__VeriFast_wrapper` | forwarding wrapper `append_owned_into_iter__VeriFast_wrapper` removed; `&mut vec` shape restored + 4 ghost lines | same |

`len` was not re-derived: the existing `iter_len` / `iter_len_mut` wrappers are kept as assumed functions on stock (the private profile proves them through a compiler-bound bridge; that bridge is a tool change, not available on 26.10).

## Private strict stage, same check
Edge 2 fails at `IntoIter::as_raw_mut_slice` with both the stock checker and the private checker (d9b20d37…). The five edits above have not been ported back to the strict stage (would need re-verification with unwind paths). OPEN.
