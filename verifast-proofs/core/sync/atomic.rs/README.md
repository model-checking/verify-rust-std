# Challenge 7 · Atomic storage and data races

This proof accompanies the Kani contracts for PR #683. It checks how the public atomic methods acquire and return permission to a particular slot, from the `from_ptr` constructor through the ordered compiler intrinsic. It also verifies clients that share one reference between two POSIX workers and recover the ordinary storage.

The suite verifies `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`. Both have native 8-bit CAS. AArch64 supplies the 128-bit cases. The thread proofs, linked examples and negative controls run on the x86-64 host.

> **Real upstream stdlib bug found during verification ([`rust-lang/rust#166918`](https://github.com/rust-lang/rust/issues/166918)):** On `EMULATE_ATOMIC_BOOL` targets (`riscv32`, `riscv64`, `loongarch32`, `loongarch64`), `AtomicBool::compare_exchange` and `compare_exchange_weak` unconditionally perform an atomic RMW write (`fetch_or(false)` or `swap(new)`) even when the comparison fails and returns `Err(old)`. This contradicts Rust's documented atomic memory model (*"A `compare_exchange` or `compare_exchange_weak` that does not succeed is not considered a write"*) and triggers a Data Race UB under Miri when paired with a concurrent non-atomic read (reproduced on `rustc 1.102.0-nightly (852931e6d 2026-12-01)` for `riscv64gc` and `loongarch64`, while passing on `x86_64`). Per [General Rules](../../../../doc/src/general-rules.md#solution-requirements), runtime stdlib logic cannot be modified prior to upstream incorporation; this companion therefore restricts its target scope to native 8-bit CAS targets (`x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`). See the standalone reproducer in [`checks/upstream_bug_166918_miri.rs`](checks/upstream_bug_166918_miri.rs).

## Run from the repository root

```sh
bash verifast-proofs/check-verifast-proofs.sh
bash verifast-proofs/check-verifast-proofs-negative.sh
```

To iterate on the atomic proof alone, use its [positive entrypoint](verify.sh) or [negative entrypoint](../atomic.rs-negative/verify.sh). Both compare the five [source snapshots](original/) with `library/core/src` via [check-sources.sh](check-sources.sh) before starting the toolchain, create disposable directories for the annotated crate, compiler output and mutations, and run all checks sequentially without Python dependencies.

The [builder](build-linux-tools.sh) runs on Linux x86-64 with rustup, Cargo, GNU make, a C toolchain, Git, curl, tar, awk and jq. A cold run downloads and verifies the pinned VeriFast, decoder and OCaml dependencies, installs missing components of `nightly-2026-11-21` and builds the verifier, MIR exporter and refinement checker. `ATOMIC_TOOL_CACHE` selects the persistent build directory (default: `atomic-verifast-5b7d6f52` under `RUNNER_TEMP` or `$HOME/.verifast`). `ATOMIC_VERIFAST_DIR` selects an existing patched installation whose `complete` build key matches the current patch, builder and platform lockfile.

After an intentional upstream source change, run `bash verifast-proofs/core/sync/atomic.rs/update.sh`, review the [annotation diffs](specs/) against the new sources and rerun both entrypoints.

## Proof structure

1. Pick a row in the [constructor manifest](part1-manifest.tsv), [permission inventory](permission-inventory.tsv) or [intrinsic manifest](intrinsic-manifest.tsv). The zero-dependency Rust checker [check_mir.rs](checks/check_mir.rs) verifies all entries against the [challenge specification](../../../../doc/src/challenges/0007-atomic-types.md), follows every public method to its helper and instantiated compiler intrinsic in the live MIR export (with calling basic blocks), and traces compiled `Ordering` branches and return/unwind tails.
2. Read the [layered annotations](specs/). Each run overlays only the contracts for one slot interpretation (`access`, `rmw`, `pointer-access`, `pointer-rmw`, `u32`, `readonly`) on a fresh copy of `core`, checks production token identity with [source_tokens.rs](tool-tests/source_tokens.rs), verifies native MIR refinement, and runs VeriFast on the selected production roots and clients.
3. Follow `borrowed_pair` through both joins in [checks/threads/](checks/threads/). Worker interfaces are extracted from verified single-call witnesses after checking exact forwarding bodies and single MIR call edges, and the host examples link and execute against repository `core`.
4. Read [TRUSTED-BASE.md](TRUSTED-BASE.md) for trusted boundaries, the 15-file / 124-hunk `verifast-core.patch` audit table, and CTFE/projection checks. The [negative entrypoint](../atomic.rs-negative/verify.sh) names the expected failure obligation for every mutation.

## Challenge 7 requirements and coverage

| Obligation | Verification | Evidence |
| --- | --- | --- |
| Part 1, all 12 unsafe constructors | `from_ptr` designates the input slot and `as_ptr` projects the same address across all 12 atomic types (including `AtomicI128` / `AtomicU128` on AArch64). Clients start from initialized, aligned storage, borrow it and recover ordinary access after returning all shares. | [part1-manifest.tsv](part1-manifest.tsv), [width.rs](checks/width.rs), [u32.rs](checks/u32.rs), [bool.rs](checks/bool.rs) |
| Part 1, `AtomicPtr<T>` | For pointee sizes 0, 1, 2, 3 and 4 bytes, the pointer-sized slot stays the same and its payload may be null. Raw-slot type, pointee and metadata witnesses distinguish thin pointers, slices and references. | [pointer-view.rs](checks/pointer-view.rs), [pointer-shape.rs](checks/pointer-shape.rs) |
| T7, a harness for every Kani contract | Kani compiler metadata binds all 186 contracts in `sync/atomic.rs` on x86-64 (216 on AArch64) and all 41 in `intrinsics/mod.rs` (both targets) to at least one `proof_for_contract` harness. | [original/atomic.rs](original/atomic.rs), [original/intrinsics/mod.rs](original/intrinsics/mod.rs) |
| Part 2, 14 listed helpers | Verified generic `store`, `load`, `swap`, `add`, `sub`, strong/weak `compare_exchange`, `and`, `nand`, `or`, `xor`, `max`, `umax` and `umin` (plus signed `min` via Part 3) require permission at the actual destination. Public nonvolatile loads and stores forward `VOLATILE=false`. | [permission-inventory.tsv](permission-inventory.tsv), [check_mir.rs](checks/check_mir.rs) |
| Part 2, optional panics | Invalid store orders (`Acquire`, `AcqRel`), invalid load orders (`Release`, `AcqRel`), and invalid CAS failure orders (`Release`, `AcqRel`) retain the caller's lifetime share on continuing unwind. | [access.diff](specs/access.diff), [pointer-access.diff](specs/pointer-access.diff), [negative suite](../atomic.rs-negative/verify.sh) |
| Part 3, 91 intrinsic/ordering entries | Every challenge ordering (including all 15 legal pairs for strong and weak CAS) is joined to an instantiated MIR call and verified generic helper: 810 integer permissions on x86-64, 972 on AArch64, plus 25 pointer RMW edges. | [intrinsic-manifest.tsv](intrinsic-manifest.tsv), [check_mir.rs](checks/check_mir.rs) |
| UB, data races | Any positive ordinary fraction at any overlapping byte `0 <= i < 4` contradicts a writable atomic word permission (`frac == 1`). The dedicated `readonly` profile proves read-only fractional atomic borrows (`0 < af < 1`) coexist with concurrent ordinary non-atomic reads of the exact same address for both `AtomicBool` and `AtomicU32` (`load`, guaranteed-failing `compare_exchange`, and `compare_exchange_weak`, with `EMULATE_ATOMIC_BOOL == false` and compiled production MIR bridge checks) across single-threaded witnesses on x86-64/AArch64 and two-worker POSIX clients linked against repository `core`; potentially-writing CAS (including same-value `current == new`), `store`, and concurrent ordinary writes are rejected. Two POSIX workers also share full writable views and recover ordinary storage after both joins; disjoint U16/U8 and same-slot U16 load/load verify; early ordinary access, overlapping width borrows and premature lifetime end fail. | [storage.rs](checks/storage.rs), [ranges.rs](checks/ranges.rs), [readonly.rs](checks/readonly.rs), [checks/threads/](checks/threads/), [negative suite](../atomic.rs-negative/verify.sh) |
| UB, dangling or misaligned places | `from_ptr` consumes a borrow of live storage with atomic alignment; reference and raw projections preserve origin; host workers join before parent storage goes out of scope. | [borrow.diff](specs/borrow.diff), [layout.rs](checks/layout.rs), [pointer-slot.diff](specs/pointer-slot.diff) |
| UB, uninitialized loads | Borrows start from initialized typed storage; negative CI rejects both sealing an uninitialized U32 slot and passing it directly to `AtomicU32::from_ptr`. Local Kani runs also verify with `-Z uninit-checks`. | [u32.rs](checks/u32.rs), [owned-u32.rs](checks/owned-u32.rs), [negative suite](../atomic.rs-negative/verify.sh) |
| UB, invalid intrinsic use | Contracts constrain slot, scalar/pointer shape, width, legal ordering and value invariant. Kani intrinsic wrappers also restrict legal `AtomicOrdering` values (8 negative ordering checks). | [TRUSTED-BASE.md](TRUSTED-BASE.md), [kani-negative-ordering.sh](checks/kani-negative-ordering.sh) |
| UB, producing invalid values | Bool bytes stay `0`/`1`; strong CAS distinguishes mismatch while weak CAS admits spurious failure; returned pointers remain opaque payloads; `AtomicBool::compare_exchange(_weak)` native MIR branches are checked for all 8 `(Ok/Err) x (0/1)` outcomes; target-constant dead code in `AtomicBool::swap` is gated by [bool-swap.awk](checks/bool-swap.awk). | [bool-rmw.rs](checks/bool-rmw.rs), [bool_cas_byte_client.rs](checks/bool_cas_byte_client.rs), [pointer-access.rs](checks/pointer-access.rs) |

### Verification summary by profile

| Profile | x86-64 | AArch64 | Checks |
| --- | ---: | ---: | --- |
| Enabled scalar types | 10 integer, Bool, `*mut T` | 12 integer, Bool, `*mut T` | Target MIR inventory and compile-time size/alignment assertions |
| Challenge Part 1 constructors | 10 | 12 | `from_ptr` and `as_ptr` root receipts and clients (12 distinct types total) |
| Challenge Part 2 helpers | 14 | 14 | Generic helper contracts, plus `atomic_min` through Part 3 |
| Challenge Part 3 entries | 91 | 91 | Instantiated ordering calls and MIR route checks |
| Integer method permissions | 810 | 972 | Type-specific public method to helper and ordered intrinsic edges |
| Pointer RMW permissions | 25 | 25 | Five byte/bit methods across all five orderings; element-step MIR scaling |
| Two-worker clients | 5 verified, linked and executed | — | U32, Bool, pointer, mixed-width and read-only concurrent pairs on x86-64 host |

On both targets, a by-value witness starts from an initialized `AtomicU32`, constructs `Atomic_own`, calls `Atomic_share_full`, ends the borrow and recovers the owned value; its companion negative control verifies `Atomic_own` cannot derive `false`. [owned-u32.rs](checks/owned-u32.rs)

## Kani verification, OS page permissions, and reproduction

**PR scope boundary for Kani CI.** Consistent with other `verify-rust-std` challenge PRs, this PR leaves `.github/workflows/` and shared upstream [run-kani.sh](../../../../scripts/run-kani.sh) unmodified (so PR Kani CI runs upstream `scripts/run-kani.sh` with `--output-format=terse --no-assert-contracts`). The local/reviewer verification recipe below runs full `--output-format=regular` cover checks (`check-kani-log`), `-Z uninit-checks`, T7 metadata completeness, and direct-callsite illegal-ordering rejection (`kani-negative-ordering.sh`).

**Initialization.** Repository-wide Kani CI leaves `-Z uninit-checks` disabled (see [#733](https://github.com/model-checking/verify-rust-std/issues/733)). Local Kani verification exercises the load helpers, intrinsic wrappers, public loads, `compare_exchange` on `AtomicBool`, pointer-sized constructors and all `rmw_*` harnesses in both default mode and `-Z uninit-checks`.

**OS page permissions for loads.** Under pinned Kani `87c87010`, `ub_checks::can_dereference(dst)` implies `ub_checks::can_write(dst as *mut T)`. Both check object bounds and alignment; `can_dereference` also checks initialization and value validity. Neither models OS page-table protections. On x86-64 and AArch64, `Relaxed` loads of at most 8 bytes rely on the target's documented guarantee for read-only pages. For every other supported atomic load (including `Acquire`/`SeqCst` on `u32` and AArch64 `Relaxed` on `u128`), the caller must provide a writable OS page mapping. VeriFast requires writable storage for every atomic load. [Pinned Kani predicates](https://github.com/model-checking/kani/blob/87c87010eda7797d7fa14033ca68bcbe17184a63/library/kani_core/src/mem.rs#L35-L79), [target load guarantees](original/atomic.rs#L159-L190)

**Illegal ordering rejection on Kani intrinsic wrappers.** The four ordering-restricted wrappers (`atomic_load_wrapper`, `atomic_store_wrapper`, `atomic_cxchg_wrapper`, `atomic_cxchgweak_wrapper`) enforce legal `AtomicOrdering` preconditions. [kani-negative-ordering.sh](checks/kani-negative-ordering.sh) injects four positive controls and eight illegal-ordering callsite harnesses (with zero `#[kani::stub_verified]`) into a temporary copy of `library/` (excluding `library/target`) and runs Kani with direct callsite contract assertions, confirming legal orderings pass while `Release`/`AcqRel` on load and compare-exchange failure and `Acquire`/`AcqRel` on store fail at the corresponding `#[requires]` check.

To reproduce the targeted Kani run (**176** harnesses / **174** non-panicking on `x86_64`; **200** harnesses / **198** non-panicking on `aarch64`), check exact expected harness set membership, verify every non-panicking harness's exact post-call `cover` description, source location and `SATISFIED` status, verify T7 metadata completeness (`186`/`41` on `x86_64`; `216`/`41` on `aarch64`), and run the positive/negative ordering checks with the same pinned Kani binary (`KANI`, defaulting to `kani_build/scripts/kani` built from [kani-version.toml](../../../../tool_config/kani-version.toml) per [run-kani.sh](../../../../scripts/run-kani.sh)):

~~~bash
(
    set -euo pipefail
    ulimit -S -v 8388608
    export KANI="${KANI:-$PWD/kani_build/scripts/kani}"
    expected_commit=$(awk -F'"' '/^commit[[:space:]]*=/{print $2; exit}' tool_config/kani-version.toml)
    kani_root=$(cd "$(dirname "$KANI")/.." && pwd)
    actual_commit=$(git -C "$kani_root" rev-parse --verify HEAD 2>/dev/null || true)
    echo "Pinned Kani commit: $expected_commit; active checkout ($kani_root): ${actual_commit:-<none>}"
    test "$actual_commit" = "$expected_commit"
    git -C "$kani_root" diff --quiet HEAD
    "$KANI" --version
    arch=$(uname -m)
    case $arch in
        x86_64)  ints=(i8 u8 i16 u16 i32 u32 i64 u64 isize usize); exp_atomic=186 ;;
        aarch64) ints=(i8 u8 i16 u16 i32 u32 i64 u64 isize usize i128 u128); exp_atomic=216 ;;
        *) echo "Unsupported host architecture: $arch" >&2; exit 1 ;;
    esac
    exp_intr=41
    target_dir=$(mktemp -d)
    trap 'rm -rf -- "$target_dir"' EXIT
    {
        printf 'sync::atomic::verify::%s\n' \
            harness_atomic_isize_from_ptr harness_atomic_usize_from_ptr \
            harness_atomic_load_ptr_u8 harness_safe_load_bool harness_safe_load_ptr \
            harness_safe_load_panics_on_release harness_safe_load_panics_on_acqrel \
            harness_safe_compare_exchange_bool
        for t in "${ints[@]}"; do
            printf 'sync::atomic::verify::harness_atomic_load_%s\n' "$t"
            printf 'sync::atomic::verify::harness_safe_load_%s\n' "$t"
            for m in compare_and_swap swap fetch_add fetch_sub fetch_and fetch_nand fetch_or fetch_xor fetch_max fetch_min; do
                printf 'sync::atomic::verify::rmw_%s::%s\n' "$t" "$m"
            done
        done
        for m in compare_and_swap swap fetch_and fetch_or fetch_xor fetch_nand fetch_not; do
            printf 'sync::atomic::verify::rmw_bool::%s\n' "$m"
        done
        for m in compare_and_swap swap fetch_and fetch_or fetch_xor; do
            printf 'sync::atomic::verify::rmw_ptr::%s\n' "$m"
        done
        for o in relaxed acquire seqcst; do
            printf 'intrinsics::verify::harness_intrinsic_atomic_load_%s\n' "$o"
        done
        for o in relaxed release seqcst; do
            printf 'intrinsics::verify::harness_intrinsic_atomic_store_%s\n' "$o"
        done
        for w in cxchg cxchgweak; do
            for s in relaxed acquire release acqrel seqcst; do
                for f in relaxed acquire seqcst; do
                    printf 'intrinsics::verify::harness_intrinsic_atomic_%s_%s_%s\n' "$w" "$s" "$f"
                done
            done
        done
    } | sort -u > "$target_dir/expected.txt"
    export CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=1 CARGO_INCREMENTAL=0
    rustc --edition=2021 -O verifast-proofs/core/sync/atomic.rs/checks/check_mir.rs -o "$target_dir/check-mir"
    for mode in default uninit; do
        flags=()
        if [[ $mode == uninit ]]; then flags=(-Z uninit-checks); fi
        log="$target_dir/$mode.log"
        "$KANI" verify-std library \
            -Z unstable-options -Z function-contracts -Z mem-predicates -Z float-lib \
            -Z c-ffi -Z loop-contracts -Z quantifiers -Z stubbing --no-assert-contracts \
            --jobs=1 --output-format=regular --target-dir "$target_dir/$mode" "${flags[@]}" \
            --harness harness_atomic_isize_from_ptr --harness harness_atomic_usize_from_ptr \
            --harness harness_atomic_load_ --harness harness_intrinsic_atomic_load_ \
            --harness harness_intrinsic_atomic_store_ \
            --harness harness_intrinsic_atomic_cxchg_ --harness harness_intrinsic_atomic_cxchgweak_ \
            --harness harness_safe_load_ --harness harness_safe_compare_exchange_bool \
            --harness verify::rmw_ --cbmc-args --object-bits 12 | tee "$log"
        "$target_dir/check-mir" check-kani-log "$log" "$target_dir/expected.txt" \
            library/core/src/sync/atomic.rs library/core/src/intrinsics/mod.rs
        meta=$(find "$target_dir/$mode" -name 'core-*.kani-metadata.json' | head -n 1)
        test -n "$meta"
        jq -e --argjson ea "$exp_atomic" --argjson ei "$exp_intr" '
            def check($rel; $exp):
                ([.contracted_functions[] | select(.file | endswith($rel))]) as $all
                | ($all | length) == $exp and all($all[]; (.harnesses | length) > 0);
            check("sync/atomic.rs"; $ea) and check("intrinsics/mod.rs"; $ei)
        ' "$meta" >/dev/null
    done
    bash verifast-proofs/core/sync/atomic.rs/checks/kani-negative-ordering.sh
)
~~~

## Borrow protocols and remaining limits

The proof supports two complementary borrow protocols over suitably aligned, initialized ordinary storage:

1. **Writable atomic borrow (`frac == 1`)**: seals all ordinary permissions for the borrowed range, transfers atomic read/write/RMW shares across POSIX workers, joins both workers, and ends the borrow to recover full ordinary access. Disjoint adjacent storage remains accessible throughout.
2. **Read-only fractional atomic borrow (`0 < af < 1`)**: splits full writable storage `[1](*p |-> val)` (`ro_bool_content` / `ro_u32_content` bundles `[af]atomic_points_to` with `[1 - af]` ordinary read permission, preventing read-only `.rodata` / `&'static` fractional shares from constructing a CAS-capable atomic borrow) while permitting concurrent ordinary non-atomic reads alongside atomic loads and guaranteed-failing `compare_exchange(_weak)` (where the slot invariant rules out `current == val`, guaranteeing zero writes) on the same address. Potentially-writing CAS (including same-value `current == new`), `store`, RMWs, and concurrent ordinary writes are rejected; after both workers join and the borrow ends, the split fractions merge back to full writable storage.

Two legal Rust patterns remain outside these protocols and require a committee ruling on Challenge 7 coverage:

1. Operation-level overlapping mixed-width views (Gate 3-B), including overlapping reads of different widths or accesses separated by synchronization (mixed-width clients cover disjoint slots and same-width loads).
2. Ordinary writes or post-writable-borrow ordinary reads after joining the last worker *before* executing the ghost borrow-end step (clients recover all shares and end the ghost borrow immediately after `join`, emitting zero runtime instructions).

| Deferred obligation | Evidence supplied |
| --- | --- |
| Direct `AtomicU32::new` transmute verification | PR #683's Kani coverage and VeriFast clients starting from initialized U32 storage or an existing `AtomicU32`. |
| Generic `update`, `try_update` and `fetch_update` callback wrappers | Kani coverage and verified `load` and `compare_exchange_weak`. |
| Internal initialized-byte projection lemma immediately after word recovery | Ordinary U32 reads and writes after recovery, exclusion at every overlapping byte, and a separately initialized byte round trip. |
| Direct `usize::wrapping_mul` proof and general pointer provenance | Compiled element-step access footprint (`check_mir.rs`) and verified byte methods. Pointer payloads carry no permission to dereference the pointee. |
