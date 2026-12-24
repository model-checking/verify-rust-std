#!/bin/sh
set -eu
artifact_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
verifier=${1:-verifast}
refinement=${2:-refinement-checker}
compiler=${3:-rustc}
target=${4:-"$artifact_dir/full/source/atomic.rs"}
logs="$artifact_dir/check-logs"
mkdir -p "$logs"
if test "$#" -ge 4; then
    sh "$artifact_dir/check-source-inputs.sh" "$target"
else
    sh "$artifact_dir/check-source-inputs.sh"
fi
sh "$artifact_dir/generate-checks.sh"
sh "$artifact_dir/run_tool_checks.sh" "$verifier" "$refinement"
"$verifier" -skip_specless_fns -allow_assume -verbose 1 "$artifact_dir/full/verified/lib.rs" > "$logs/verified.log" 2>&1
for atomic_type in bool i8 u8 i16 u16 i32 u32 i64 u64 i128 u128 isize usize '*mut T'; do
    grep -Fq "Verifying function 'atomic::Atomic::<$atomic_type>::from_ptr'" "$logs/verified.log"
done
for helper in store load swap add sub compare_exchange compare_exchange_weak and nand or xor max min umax umin; do
    grep -Fq "Verifying function 'atomic::atomic_$helper'" "$logs/verified.log"
done
"$verifier" -skip_specless_fns -allow_assume "$logs/generated/clients/lib.rs" > "$logs/clients.log" 2>&1
if grep -Eq 'Detected an inconsistency after axiom instantiations' "$logs/verified.log" "$logs/clients.log"; then
    echo 'ERROR: the atomic proof emitted an axiom-consistency warning.' >&2
    exit 1
fi
"$refinement" "$artifact_dir/full/base/lib.rs" "$artifact_dir/full/verified/lib.rs" > "$logs/refinement.log" 2>&1
"$compiler" --crate-type lib --emit=metadata -o "$logs/layout.rmeta" "$artifact_dir/full/layout/lib.rs" > "$logs/layout.log" 2>&1
"$compiler" --edition=2021 --crate-type lib --emit=llvm-ir -o "$logs/intrinsic-codegen.ll" "$artifact_dir/full/intrinsic-codegen-probe.rs" > "$logs/intrinsic-codegen.log" 2>&1
"$verifier" -skip_specless_fns -verbose 1 "$artifact_dir/tool-tests/macro_contract_positive.rs" > "$logs/macro-positive.log" 2>&1
if "$verifier" -skip_specless_fns -verbose 1 "$artifact_dir/tool-tests/macro_contract_negative.rs" > "$logs/macro-negative.log" 2>&1; then
    echo 'ERROR: the invalid second macro expansion was accepted.' >&2
    exit 1
fi
grep -Eq "Verifying function 'second'" "$logs/macro-negative.log"
grep -Eq 'Cannot prove condition' "$logs/macro-negative.log"
if "$verifier" -skip_specless_fns -allow_assume "$logs/generated/negative-write/lib.rs" > "$logs/negative-write.log" 2>&1; then
    echo 'ERROR: the non-atomic write was accepted.' >&2
    exit 1
fi
grep -Eq 'No matching heap chunks: points_to_' "$logs/negative-write.log"
if "$verifier" -skip_specless_fns -allow_assume "$logs/generated/negative-value/lib.rs" > "$logs/negative-value.log" 2>&1; then
    echo 'ERROR: the invalid boolean representation was accepted.' >&2
    exit 1
fi
grep -Eq 'Cannot prove.*AtomicBool_inv' "$logs/negative-value.log"
for negative in wrong-operand wrong-sign wrong-scalar uninitialized-read shared-initialization nonvolatile-initialization missing-storage escaping-lifetime mmio-nonvolatile-read mmio-nonvolatile-write mmio-reuse mmio-missing-permission mmio-misaligned mmio-wrong-width; do
    if "$verifier" -skip_specless_fns -allow_assume "$logs/generated/negative-$negative/lib.rs" > "$logs/negative-$negative.log" 2>&1; then
        echo "ERROR: negative control $negative was accepted." >&2
        exit 1
    fi
done
grep -Eq 'Cannot prove.*atomic_binary_types' "$logs/negative-wrong-operand.log"
grep -Eq 'Cannot prove.*atomic_signed_type' "$logs/negative-wrong-sign.log"
grep -Eq 'Cannot prove.*atomic_scalar_type' "$logs/negative-wrong-scalar.log"
grep -Eq 'No matching heap chunks:.*atomic_points_to' "$logs/negative-uninitialized-read.log"
grep -Eq 'No matching heap chunks: points_to_' "$logs/negative-shared-initialization.log"
grep -Eq 'Cannot prove.*int_of_const' "$logs/negative-nonvolatile-initialization.log"
grep -Eq 'No matching heap chunks:.*frac_borrow' "$logs/negative-missing-storage.log"
grep -Eq 'No matching heap chunks:.*frac_borrow' "$logs/negative-escaping-lifetime.log"
grep -Eq 'Cannot prove.*int_of_const' "$logs/negative-mmio-nonvolatile-read.log"
grep -Eq 'Cannot prove.*int_of_const' "$logs/negative-mmio-nonvolatile-write.log"
grep -Eq 'No matching heap chunks:.*mmio_read_step' "$logs/negative-mmio-reuse.log"
grep -Eq 'No matching heap chunks:.*mmio_read_step' "$logs/negative-mmio-missing-permission.log"
grep -Eq 'Cannot prove condition' "$logs/negative-mmio-misaligned.log"
grep -Eq "No matching heap chunks:.*mmio_read_step" "$logs/negative-mmio-wrong-width.log"
rm -f "$logs/layout.rmeta" "$logs/normalized-source.rs"
echo 'All positive checks passed; all required negative controls were rejected.'
