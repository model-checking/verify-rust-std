# B-tree node VeriFast proofs (Challenge 4)

Unbounded, generic memory-safety and unwind-safety verification for
`library/alloc/src/collections/btree/{node.rs,borrow.rs,mem.rs}` using
VeriFast 26.10 + `refinement-checker --check-unwind`.

## Repository-standard structure

- `original/{lib,node,borrow,mem}.rs`: verbatim snapshots of
  `library/alloc/src/collections/btree/{node,borrow,mem}.rs` (checked via
  `diff -u` on every run).
- `verified/{lib,node,borrow,mem}.rs` + `verified/ghost.rsspec`: exact copies of
  `original/` augmented solely with VeriFast ghost annotations (`//@`,
  `/*@ ... @*/`, and `//~allow_dead_code`). Stripping ghost comments yields
  byte-for-byte identity with `original/`.
- `inventory.tsv`: authoritative 131-body coverage manifest (4 in `borrow.rs`,
  4 in `mem.rs`, 123 in `node.rs`), enforced 1-to-1 against both
  `refinement-checker` exported MIR bodies and VeriFast proved bodies.
- `callers/split_root_callers.rs`: models the three production calls in
  `map.rs` and `map/entry.rs` using verbatim production non-`move` closures.
  `CursorMut` models `CursorMutKey`'s four fields; `MapState` projects the
  map's root and length. These focused clients verify real root-splitting and
  post-insert handle consumption without verifying full map ordering.
- `../node.rs-negative/{verify.sh,update.sh}`: runs 17 embedded mutation cases
  (11 targeting node/memory proofs, 2 targeting callers, 3 targeting borrowed-
  closure `recover_own=false` / terminal `drop_ready` / mixed-capture ownership,
  and 1 targeting strict refinement). Every mutant passes a `rustc` compile
  guard and must fail at its expected VeriFast or `refinement-checker`
  diagnostic after a passing clean control.
- `specs/{std_extra.rsspec,std_overlay.patch}`: external Rust specifications
  and a single unified overlay applied to a disposable copy of stock
  `bin/rust/` (stock VeriFast files are never modified in place).
- `verifast-patches/`: 4 disjoint component patches on pinned VeriFast 26.10
  (`f76012fb518703b1d98e243ac4f487f16877cfcb`) + `build.sh`.

## Coverage and soundness gates

Every full verification run enforces, under **both** `-C debug-assertions=on`
and `-C debug-assertions=off`:

- **131 / 131 exported MIR bodies verified** (`0 errors found`, strictly
  positive verified statement count, zero `-skip_specless_fns`, zero global
  `-allow_dead_code`).
- **131 / 131 strict MIR refinement checks** via
  `refinement-checker --check-unwind`.
- **25 caller items** matched by full name (6 functions, 3 closures, 7 lemmas,
  6 checked call/drop obligations, 3 trusted pack conversions). Every caller
  focus slice requires strictly positive verified statements except the
  explicitly documented `OccupiedEntry_send` lemma (where `is_Send == false`,
  so it supplies no evidence about thread transfer for the production map).
- `--check-prod-diff` compares all three production caller tails (from
  `insert_recursing` through end-of-method), verifies byte-for-byte identity
  between `original/`, ghost-stripped `verified/`, and `library/`, checks
  `library/contracts/safety/src/runtime.rs` passthrough, and validates
  `inventory.tsv`.
- Every VeriFast run rejects Redux axiom inconsistency warnings;
  `specs/std_overlay.patch` removes the unsound upstream
  `field_ptr_provenance_injective` auto-lemma in `prelude_core.rsspec` (which
  triggers a Redux inconsistency on offset-0 nested `#[repr(C)]` types such as
  `InternalNode.data` / `LeafNode.parent`).

## What the caller contracts establish

`insert_recursing` returns `leaf_data_valid` for the actual target leaf with
`0 <= idx < target_len <= node_capacity()`, tracking the fresh right leaf
through parent splits and root replacement via `split_path` and `connect_path`.
The cursor methods consume the returned handle with `left_edge`/`right_edge`
and restore `cursor_ready` at `n + 1` (exercised sequentially by
`insert_twice`). `VacantEntry::insert_entry` updates map length via a second
reborrow, constructs `OccupiedEntry` with `handle.forget_node_type()`, and
feeds `OccupiedEntry::into_mut`. `DormantMutRef`'s `dormant_content(t, ptr,
val_inv)` binds each reborrow token to its exact pointee address. These
contracts establish memory safety and target-leaf index bounds rather than full
sorted key-value functional correctness.

## VeriFast 26.10 patches & trusted boundary

User proofs in `verified/`, `callers/`, and `specs/` contain **zero**
`assume()`, `assume(false)`, or `junk()` calls. The 4 component patches in
`verifast-patches/` apply cleanly to pinned VeriFast 26.10
(`f76012fb518703b1d98e243ac4f487f16877cfcb`, Rust `nightly-2026-09-25`):

| Patch | Component | Summary |
| :--- | :--- | :--- |
| `01-mir-exporter.patch` | `vf_mir_exporter` + `vf_mir.capnp` | Preserves overflow checks (`preserve-overflow-checks`), exports closure specs (`closure-specs`), fixed-array projections, raw-pointer projections, `PhantomData`, and external macro callsite spans |
| `02-mir-translator.patch` | `vf_mir_translator` + `rust_fe` | External `.rsspec` loading, `-rust_local_drop`, `-rust_restricted_contracts`, `FnOnce` closure contracts with reference-capture witnesses and `/*@::after`/`/*@::on_unwind` call-edge hooks, `for`-loop invariants, `Copy`/`Freeze` bounds, named `ens \|res\|`, and trivially-droppable no-unwind contracts |
| `03-verifier-prover.patch` | `assertions.ml`, `verifast*.ml`, `simplex.ml`, `redux.ml` | Fractional merge across reborrows, `drop_ready` / `<T>.own` subsumption separating destruction from callable ownership recovery, nested struct auto-open/close, Simplex zero-coefficient bugfix, and Redux diagnostic bugfix avoiding unconditional eager `pprint`/`pprint_poly` string allocation on nested `last_field_ptr` DAGs (zero logical change) |
| `04-refinement-checker.patch` | `refinement_checker` | Strict unwind and MIR `Drop` edge refinement (`--check-unwind`) and raw-pointer projection refinement |

### Trusted conversions inside the patched translator

The translator emits internal `#assume(false)` bodies in two places:

1. **`__fn_once_pack`**: converts a closure's capture predicate into
   `std::ops::fn_once_spec`, backed by separately verified
   `__fn_once_call_check` (normal + unwind) and `__fn_once_drop_check`
   obligations for each closure. Borrowed-capture closures set the 7th
   `recover_own` parameter to `false`, preventing `fn_once_drop` from ever
   recovering callable `<F>.own`, while still requiring `<T_i>.own` for every
   non-reference capture. `drop_in_place` consumes terminal opaque
   `std::ops::drop_ready<T>` (no rule maps `drop_ready` back to `<F>.own`).
2. **Trivially-droppable no-unwind auto-lemma**: emits
   `may_unwind_drop::<T>() == false` when every translated field passes
   `type_is_trivially_droppable` and the MIR ADT `implements_drop` flag is
   false (structural check in the translator; does not query `rustc`'s
   `needs_drop`).

## Running

```bash
# Full verification with a prebuilt patched VeriFast 26.10 tool
VERIFAST_HOME=/tmp/ch4-phase0/tool bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh

# Self-contained CI build + full verification
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --ci

# Offline rebuild using cached source/vfdeps/decoder
VERIFAST_OFFLINE=1 \
VERIFAST_SOURCE=/tmp/ch4-vf2610-dev/verifast \
VERIFAST_DEPS=/tmp/vfdeps-adf88dc \
VERIFAST_DECODER_BIN=/tmp/ch4-vf2610-dev/decoder/bin \
VERIFAST_CARGO_TARGET_DIR=/tmp/ch4-vf2610-dev/wave1c-cache/target \
bash verifast-proofs/alloc/collections/btree/node.rs/verifast-patches/build.sh /tmp/ch4-phase0/tool

# Fast standalone checks (no VERIFAST_HOME required)
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --check-prod-diff
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --inventory
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --test-updater

# 17-case negative mutation test suite
VERIFAST_HOME=/tmp/ch4-phase0/tool bash verifast-proofs/alloc/collections/btree/node.rs-negative/verify.sh
```

## Complementary verification with Kani

VeriFast proves unbounded, generic (`K`, `V`, `A`, arbitrary height, unwinding)
memory safety across all 131 MIR bodies. Complementary bounded concrete checks
(60 harnesses covering niche types, ZSTs, `!Freeze`, over-aligned types,
`ValMut`/`Dying`, 2-level internal merge/steal, `insert_recursing`, and 6
`#[requires]`/`#[ensures]` contracts verified via `#[kani::proof_for_contract]`)
live in the bottom `#[cfg(kani)] mod verify` block of
`library/alloc/src/collections/btree/node.rs`.

## Maintaining against upstream `library/` changes

Run `bash update.sh` in a clean proof directory, or run
`verifast-proofs/patch-verifast-proofs.sh` from `verifast-proofs/`. These
maintenance scripts target single-writer refreshes and automated subtree updates
(`.github/workflows/update-subtree.yml`). The top-level updater holds a
worktree-scoped `flock` in `$(git rev-parse --absolute-git-dir)/patch-verifast-proofs.lock`
to serialize concurrent updater runs, runs each updater inside an isolated
sandbox (while `node.rs/update.sh` snapshots upstream inputs once before
three-way merging), rolls back installed files on merge conflicts, install-stage
I/O errors, or verification failures so zero conflict markers or partial updates
remain, and performs best-effort pre-install and pre-rollback SHA-256 checks to
avoid blindly reverting externally edited files (without guaranteeing protection
against unsynchronized sub-millisecond editor saves during rename or restore).
Run `verify.sh --test-updater` to exercise all 27 updater and coverage checks.
