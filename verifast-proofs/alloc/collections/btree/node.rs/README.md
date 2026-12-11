# B-tree node VeriFast proofs (Challenge 4)

Unbounded, generic memory-safety and unwind-safety verification for
`library/alloc/src/collections/btree/{node.rs,borrow.rs,mem.rs}` using
VeriFast 26.10 + `refinement-checker --check-unwind`.

## Repository-standard structure

- `original/{lib,node,borrow,mem}.rs`: verbatim snapshots of
  `library/alloc/src/collections/btree/{node,borrow,mem}.rs` (checked via
  `diff -u` on every run).
- `verified/{lib,node,borrow,mem}.rs` + `verified/ghost/*.rsspec`: exact copies
  of `original/` augmented solely with VeriFast ghost annotations (`//@`,
  `/*@ ... @*/`, and `//~allow_dead_code`). Stripping ghost comments yields
  byte-for-byte identity with `original/`.
- `inventory.tsv`: authoritative 131-body coverage manifest (4 in `borrow.rs`,
  4 in `mem.rs`, 123 in `node.rs`), enforced 1-to-1 against both
  `refinement-checker` exported MIR bodies and VeriFast proved bodies.
- `callers/split_root_callers.rs`: caller-side verification of all 3 real
  production `insert_recursing` / `split_root` call sites from
  `library/alloc/src/collections/btree/{map.rs,map/entry.rs}`
  (`CursorMut::insert_after_unchecked`, `CursorMut::insert_before_unchecked`,
  and `VacantEntry::insert_entry`), proving the `FnOnce` callback contract,
  closures, and `DormantMutRef` reborrow stacking are directly usable without
  axioms.
- `../node.rs-negative/`: pure-bash 12-case mutation negative test suite
  covering OOB writes, overlapping `copy_nonoverlapping`, uninit/OOB reads,
  `ValMut` aliasing, mismatched deallocation `Layout`, shared-slice OOB,
  `PanicGuard`/`Dropper`/`DropGuard` unwind bugs, `do_merge` stale parent
  links, `replace_kv` ownership errors, and `refinement-checker` tamper
  detection.
- `specs/`: external `.rsspec` specifications and `.patch` overlays applied in a
  disposable copy of stock `bin/rust/` (stock VeriFast files are never modified
  in place).
- `verifast-patches/`: pinned patches on top of VeriFast 26.10
  (`f76012fb518703b1d98e243ac4f487f16877cfcb`). See
  [verifast-patches/README.md](verifast-patches/README.md).

## Coverage and soundness gates

Every full verification run enforces, under **both** `-C debug-assertions=on`
and `-C debug-assertions=off`:

- **131 / 131 exported MIR bodies verified** (`0 errors found`, zero
  `-skip_specless_fns`, zero global `-allow_dead_code`).
- **131 / 131 strict MIR refinement checks** via
  `refinement-checker --check-unwind`.
- **18 caller verification items** (3 real callers, 3 closures, 9 `fn_once`
  bridge checks, 3 helper lemmas).
- **Zero `assume()` / `assume(false)`** in all `verified/` and `callers/`
  proofs, **zero `junk()`**, **zero trivial loop invariants**, and **zero
  Redux/axiom inconsistency warnings** (an upstream VeriFast 26.10 axiom
  unsoundness in `prelude_core.rsspec`'s `field_ptr_provenance_injective` is
  removed cleanly via `specs/prelude_core.rsspec.patch`).
- **Zero edits** to verified production function bodies in `library/` and
  verification that `library/contracts/safety/src/runtime.rs` passes tokens
  through unchanged.

## Running

```bash
# Full verification with a prebuilt patched VeriFast 26.10 tool
VERIFAST_HOME=/tmp/ch4-phase0/tool bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh

# Self-contained CI build + full verification
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --ci

# Fast standalone checks (no VERIFAST_HOME required)
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --check-prod-diff
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --inventory
bash verifast-proofs/alloc/collections/btree/node.rs/verify.sh --test-updater

# Pure-bash 12-case negative mutation test suite
VERIFAST_HOME=/tmp/ch4-phase0/tool bash verifast-proofs/alloc/collections/btree/node.rs-negative/verify.sh
```

## Complementary verification with Kani

VeriFast proves unbounded, generic (`K`, `V`, `A`, arbitrary height, unwinding)
memory safety across all 131 MIR bodies. Complementary bounded concrete checks
(niche types, ZSTs, `!Freeze`, over-aligned types, `ValMut`/`Dying`, and
`#[requires]`/`#[ensures]` contracts checked by `#[kani::proof_for_contract]`)
live in the bottom `#[cfg(kani)] mod verify` block of
`library/alloc/src/collections/btree/node.rs`.

## Maintaining against upstream `library/` changes

Run `bash update.sh` in a clean proof directory (or run
`verifast-proofs/patch-verifast-proofs.sh` from `verifast-proofs/`). The
top-level updater updates `btree/node.rs` and `btree/node.rs-negative` as an
atomic group, rolling back both directories and exiting non-zero on any dirty
tree, merge conflict, or verification failure.
