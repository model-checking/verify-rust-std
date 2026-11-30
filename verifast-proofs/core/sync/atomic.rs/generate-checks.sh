#!/bin/sh
# Generate validation crates without maintaining duplicate atomic modules.
set -eu
artifact_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
generated="$artifact_dir/check-logs/generated"
mkdir -p "$generated/shared"
cp "$artifact_dir/full/shared/atomic_intrinsics.rs" "$generated/shared/atomic_intrinsics.rs"
cp "$artifact_dir/full/shared/atomic_views_shared.rs" "$generated/shared/atomic_views_shared.rs"
fixture() {
    name=$1
    callers=$2
    mkdir -p "$generated/$name"
    cp "$artifact_dir/full/verified/lib.rs" "$generated/$name/lib.rs"
    cp "$artifact_dir/full/verified/atomic_load_volatile.md" "$generated/$name/atomic_load_volatile.md"
    cp "$artifact_dir/full/verified/atomic_store_volatile.md" "$generated/$name/atomic_store_volatile.md"
    cat "$artifact_dir/full/verified/atomic.rs" "$callers" > "$generated/$name/atomic.rs"
}
fixture clients "$artifact_dir/checks/clients.rs"
for case_name in wrong-operand wrong-sign wrong-scalar uninitialized-read shared-initialization nonvolatile-initialization missing-storage escaping-lifetime mmio-nonvolatile-read mmio-nonvolatile-write mmio-reuse mmio-missing-permission mmio-misaligned mmio-wrong-width; do
    fixture "negative-$case_name" "$artifact_dir/checks/$case_name.rs"
done
for mutation in write value; do
    perl "$artifact_dir/checks/mutate-bool-store.pl" "$mutation" "$artifact_dir/checks/clients.rs" > "$generated/mutated-$mutation.rs"
    fixture "negative-$mutation" "$generated/mutated-$mutation.rs"
done
