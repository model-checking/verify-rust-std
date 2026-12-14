# Assumption ledger — integration profile (P3 stage, VeriFast 26.10, stock spec files)

Recorded from the static assumption and wrapper-dependency scans of the staged source. Counts are for the 9 staged proof files.
Three things are kept separate, as asked: (I) initialized-value ownership, (II) generic layout / subtyping, (III) Send/Sync.

## 1. Ghost `assume` statements: 11 (private strict: 3)

| id | location | statement | class | in strict? | precedent |
|---|---|---|---|---|---|
| A1–A6 | `own_mono` lemmas: `into_iter:443`, `extract_if:120`, `vec/mod:681` (Vec), `raw_vec:218`, `raw_vec:786`, `vec_deque:179` | `assume(false)` // verifast#610 | II subtyping transport | no — strict proves these bodies down to S1/S2 | merged CH19 RawVec, CH5 LinkedList |
| S1 | `raw_vec:206` `subtype_layout` | `Layout::new::<T0>() == Layout::new::<T1>()` for subtypes | II layout | yes | covered by #610 family |
| S2 | `vec/mod:659` `upcast_prefix` | bytes valid as `T0` are valid as `T1` (subtypes) | I value interpretation under subtyping | yes | #599 assumes the same |
| S3 | `into_iter:296` (share) | `'k ⊑ lft(T)`, `'k ⊑ lft(A)` | implied bounds | yes | #599; VeriFast's own vec example |
| T-IMPLIED | `into_iter:1124`, inside target 2 `as_mut_slice` | `'a ⊑ lft(A)` from WF of `&'a mut IntoIter<T, A>` | implied bounds | no — strict has it as a precondition discharged by the private implied-bounds export | #599 assumes the same |
| T-GROW | `raw_vec:2457` `finish_grow` | `Allocator::grow` keeps the old prefix bytes | allocator contract | no — strict carries it in the edited tool spec library | Allocator docs; #599 |

With A1–A6 in place S1 and S2 are no longer reached from the `own_mono` proofs on stock; they stay in the file.

## 2. `assume_correct` functions: 30 (private strict: 20)

| group | functions | new on stock? |
|---|---|---|
| T-LEN | `iter_len`, `iter_len_mut` | yes (strict proves via compiler-bound `len` bridge). `iter_len_mut` contract changed in P3: `ref_initialized(iter.0)` dropped from req/ens |
| T-ADDR | `pointer_address`, `mutable_pointer_address` | yes (strict: `.addr()` lowering in the tool) |
| T-CAST | `cast_mut`, `same_type_cast` | yes |
| T-OFFSET | `offset_from_unsigned`, `non_null_offset` | yes |
| T-HINT | `size_hint_lower` | yes |
| T-DROPSLICE | `drop_in_place_slice` | yes |
| pointer ops | `pointer_eq`, `pointer_ne`, `non_null_add`, `non_null_increment`, `non_null_read`, `wrapping_byte_add`, `wrapping_byte_sub`, `wrapping_byte_decrement`, `dangling` | no (also in strict; superset in #599) |
| moves / getters | `take_manually_drop`, `shared_slice`, `advance_result`, `into_iter_allocator`, `into_iter_non_null`, `into_iter_len`, `into_iter_capacity`, `copy_append_elements`, `bounded_extract_range`, `trivial_clone_source`, `i8_byte` | no |

## 3. Bodiless lemmas / abstract predicates in `alloc-intrinsics.rsspec`: 5 + 1

`full_borrow_slice_at_lft_to_full_borrow`, `ch24_initialized_i8_bytes` (I: every byte is a valid `i8`), `ch24_initialized_unit_bytes` (I: ZST), `ch24_close_mut_ref_tuple`, `close_tuple_2_own` (T-TUPLE2), abstract predicate `ch24_trivial_clone_slice`. Same five lemma names appear in #599's ledger.

## 4. Per target: assumed functions reached (direct calls, and through verified wrappers)

| # | body | assumed wrappers reached | verified wrappers | assume in body |
|---|---|---|---|---|
| 1 | as_slice | iter_len, shared_slice | – | 0 |
| 2 | as_mut_slice | – | – | 1 (T-IMPLIED) |
| 3 | forget_allocation_drop_remaining | – | – | 0 |
| 4 | into_vecdeque | iter_len, non_null_offset, offset_from_unsigned, take_manually_drop | – | 0 |
| 5 | next | cast_mut, non_null_increment, non_null_read, pointer_eq, wrapping_byte_decrement | – | 0 |
| 6 | size_hint | mutable_pointer_address, offset_from_unsigned, pointer_address | exact_hint | 0 |
| 7 | advance_by | advance_result, iter_len_mut, non_null_add, wrapping_byte_sub | – | 0 |
| 9 | fold | cast_mut, non_null_increment, non_null_read, pointer_ne, wrapping_byte_decrement | fold_element | 0 |
| 11 | `__iterator_get_unchecked` | non_null_add, non_null_read | – | 0 |
| 12 | next_back | cast_mut, pointer_eq, wrapping_byte_decrement | – | 0 |
| 13 | advance_back_by | advance_result, cast_mut, dangling, iter_len_mut, same_type_cast, wrapping_byte_sub | – | 0 |
| 15 | ExtractIf::next | – | call_extract_pred | 0 |
| 16 | spec_extend (IntoIter) | – | append_into_iter | 0 |
| 17 | spec_extend (slice::Iter) | trivial_clone_source | append_shared_slice | 0 |
| 18 | from_elem i8 | i8_byte | repeated_i8 | 0 |
| 19 | from_elem u8 | – | repeated_byte | 0 |
| 20 | from_elem () | – | repeated_unit | 0 |
| 21 | from_iter (IntoIter) | iter_len, pointer_ne | append_into_iter, collect_into_vec, shift_left | 0 |
| 22 | from_iter (default) | size_hint_lower | extend_default, initialize_first, saturating_add_one | 0 |

Scan depth: wrappers named `*__VeriFast_wrapper`; calls into other specified functions (`Vec::…`, `RawVec::…`) are not expanded here.

## 5. Contract changes, private strict → integration profile (the 22 target specs)

| targets | change |
|---|---|
| 1, 3, 6, 9, 11, 15, 16, 17, 20, 21, 22 | `req` / `ens` / `on_unwind_ens` text identical |
| 4, 5, 12, 18, 19 | `req` / `ens` identical; the ghost `safety_proof` block was rewritten (private `outcome` syntax → stock) |
| 7, 13 | `req` / `ens` identical; binding `mut self` → `self` (the original) |
| 2 | precondition `lifetime_inclusion('a, lft_of_type::<A>())` removed and replaced by the in-body assume T-IMPLIED. Callers get a weaker precondition; the fact moved from "proved by the private tool" to "assumed" |
| 8, 10, 14 | whole contract removed — **not verified on stock** |
| all | `on_unwind_ens` clauses kept in the text but not checked (`-ignore_unwind_paths`) |

So no covered target claims less than in the strict profile; what changed is how much sits under each claim: 8 more ghost assumes, 10 more assumed helper functions, unwind paths unchecked, 3 bodies absent.

## 6. Kept separate
- **I. Initialized-value ownership:** S2 (subtyping only), `ch24_initialized_i8_bytes`, `ch24_initialized_unit_bytes`. `u8` needs no lemma.
- **II. Generic layout / subtyping:** A1–A6, S1. Precedent, not yet confirmed by the committee for CH24.
- **III. Sync/Send:** `IntoIter_send`, `IntoIter_sync` (`into_iter.rs:446`, `:375`) and `ExtractIf_send` (`extract_if.rs:123`) are lemmas with proof bodies, no assume, and pass in the whole-crate run. The "deferred share prototype failed Sync" item in Codex's notes is a separate experiment that is not in either stage.

## 7. Tool-level items to disclose (as CH19 did under "known limitations")
- `-ignore_unwind_paths`, `-allow_assume`, `-skip_specless_fns`.
- VeriFast 26.10 assumes `0 < size_of::<S>()` for every struct (C rule applied to Rust). Codex's private tool relaxes this to `0 <=`. HYPOTHESIS: this matters only for zero-sized struct instances; not investigated for these proofs.
