#!/usr/bin/env bash
# The negative suite sources this script to run the same baseline first.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export VFVERSION=26.10 LC_ALL=C
# The installer reads VFPLATFORM while it is unset to select its default.
set +u
VF_ROOT=$(cd ../../.. && pwd)
( . "$VF_ROOT/setup-verifast-home" )
set -u
UPSTREAM="$VF_ROOT/../library/core/src/slice"
TMPDIR_VF=$(mktemp -d)
trap 'rm -rf "$TMPDIR_VF"' EXIT

check_snapshots() {
    if ! diff -u "$UPSTREAM/iter.rs" original/slice/iter.rs ||
       ! diff -u "$UPSTREAM/iter/macros.rs" original/slice/iter/macros.rs; then
        echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
        return 1
    fi
    diff -u original/lib.rs verified/lib.rs
}

compile() {
    rustup run nightly-2026-09-25 rustc --edition 2024 "$@"
}

expand_snapshot() {
    local source=$1 output=$2
    mkdir -p "$output"
    compile -Cpanic=abort --crate-type lib "${snapshot_args[@]}" --emit=metadata --out-dir "$output" "$source/lib.rs"
    compile -Cpanic=abort --crate-type lib "${snapshot_args[@]}" -Zunpretty=expanded "$source/lib.rs" -o "$output/lib.rs"
}

check_refinement() (
    cd "$TMPDIR_VF"
    "$VF_ROOT/refinement-checker" --rustc-args "--edition 2024 -Cpanic=abort ${snapshot_args[*]}" \
        --verbose 1 original/lib.rs "$1/lib.rs"
)

check_contracts() {
    "$VF_ROOT/verifast" -rustc_args "--edition 2024 -Cpanic=abort $proof_arg" \
        -extern_spec "std=$1/chunks.rsspec" -extern_spec "vf_core_deps=$PWD/vf_core_deps.rsspec" \
        -skip_specless_fns -ignore_unwind_paths -verbose 1 "$1/proof.rs"
}

check_snapshots
compile --crate-type proc-macro safety.rs --out-dir "$TMPDIR_VF"
compile --crate-type rlib --crate-name std vf_core_deps.rs -o "$TMPDIR_VF/libvf_core_deps.rlib"
compile --crate-type rlib --cfg vf_proof vf_core_deps.rs -o "$TMPDIR_VF/libproof.rlib"
safety_ext=so; [[ $(uname) == Darwin ]] && safety_ext=dylib
snapshot_args=(--extern "std=$TMPDIR_VF/libvf_core_deps.rlib" --extern "safety=$TMPDIR_VF/libsafety.$safety_ext")
proof_arg="--extern=vf_core_deps=$TMPDIR_VF/libproof.rlib"

# Expand both copies independently. For macro spans 26.10 otherwise tries
# to compare even identical RawPtr instructions and stops at post_inc_start.
expand_snapshot original "$TMPDIR_VF/original"
expand_snapshot verified "$TMPDIR_VF/verified"
check_refinement verified

# Check the actual proof bodies in their original impls, with the original
# visibility, safety, signatures, trait resolution and non-target code.
project_crate() {
    local input=$1 output=$2
    mkdir "$output"
    compile -Cpanic=abort --crate-type lib "$proof_arg" -Zunpretty=expanded "$input/proof.rs" -o "$output/proof.rs"
    perl project.pl "$TMPDIR_VF/verified/lib.rs" "$output/proof.rs" targets.txt >"$output/lib.rs"
}
project_crate verified "$TMPDIR_VF/projected"
check_refinement projected

log="$TMPDIR_VF/verifast.log"
check_contracts verified >"$log" 2>&1 || { cat "$log"; exit 1; }
grep -E 'Verifying function |0 errors found' "$log"
grep -Eq '^0 errors found .*\(LP64\)' "$log"
# Keep duplicates so a target must be visited exactly once. Omit generated
# type lemmas and prelude proofs. Include all our handwritten ghost lemmas.
sed -nE "s/.*Verifying function '((std|cursors)::[[:alnum:]_]+)::<'a, T>::([[:alnum:]_]+)'$/\1::\3/p;
         s/.*verified\/proof\.rs.*Verifying function '([[:alnum:]_]+)'$/\1/p" "$log" |
    sort >"$TMPDIR_VF/visited"
diff -u targets.txt "$TMPDIR_VF/visited"
