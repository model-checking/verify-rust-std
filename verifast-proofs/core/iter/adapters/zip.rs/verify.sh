#!/usr/bin/env bash
set -euo pipefail

zip_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
zip_root=$(cd -- "$zip_dir/../../../../.." && pwd)
source "$zip_dir/build-verifast.sh"
zip_hint='<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::size_hint'
zip_fold='<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::SpecFold>::spec_fold'

zip_run() {
    local file=$1 rc=0
    shift
    { printf '%q ' "$@"; printf '\n'; "$@" || rc=$?; printf '\nexit=%d\n' "$rc"; } > "$file" 2>&1
    if (( rc )); then cat "$file" >&2; return "$rc"; fi
}

zip_require() {
    grep -Fq -- "$2" "$1" || { printf 'Missing [%s] in %s\n' "$2" "$1" >&2; return 1; }
}

zip_setup() {
    local flag=--locked cache key
    zip_check_output "${TMPDIR:-/tmp}"
    zip_tmp=$(mktemp -d "$(realpath -e -- "${TMPDIR:-/tmp}")/zip-verify.XXXXXXXX")
    trap 'rm -rf -- "$zip_tmp"' EXIT
    if [[ -n ${ZIP_VERIFY_LOG_DIR:-} ]]; then
        zip_check_output "$ZIP_VERIFY_LOG_DIR"
        mkdir -p -- "$ZIP_VERIFY_LOG_DIR"
        zip_logs=$(mktemp -d "$(cd -- "$ZIP_VERIFY_LOG_DIR" && pwd)/run.XXXXXXXX")
    else
        zip_logs="$zip_tmp/logs"
        mkdir -p -- "$zip_logs"
    fi
    export RUSTUP_TOOLCHAIN=nightly-2026-09-25
    unset CARGO_BUILD_TARGET
    if ! zip_run "$zip_logs/diff-zip.log" diff -u "$zip_dir/original/zip.rs" "$zip_root/library/core/src/iter/adapters/zip.rs"; then
        echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them." >&2
        return 1
    fi
    zip_run "$zip_logs/diff-roots.log" diff -u "$zip_dir/original/lib.rs" "$zip_dir/verified/lib.rs"
    zip_stock=$(zip_stock_home "$zip_tmp")
    if [[ -n ${ZIP_VERIFAST_HOME:-} ]]; then
        zip_tools=$(realpath -e -- "$ZIP_VERIFAST_HOME")
    elif [[ -n ${ZIP_VERIFAST_CACHE:-} ]]; then
        cache=$(realpath -m -- "$ZIP_VERIFAST_CACHE")
        zip_check_output "$cache"
        mkdir -p -- "$cache"
        key=$(cat "$zip_dir/verifast-patches/minimal.patch" "$zip_dir/build-verifast.sh" | sha256sum)
        key=verifast-26.10-$(uname -m)-${key%% *}
        zip_tools="$cache/$key"
        (
            flock -x 9
            if [[ ! -d $zip_tools ]]; then
                zip_run "$zip_logs/verifast-build.log" env ZIP_VERIFAST_BUILD_ROOT="$cache" VERIFAST_STOCK_HOME="$zip_stock" bash "$zip_dir/build-verifast.sh" "$key"
            fi
        ) 9>"$cache/$key.lock"
    else
        zip_run "$zip_logs/verifast-build.log" env ZIP_VERIFAST_BUILD_ROOT="$zip_tmp" VERIFAST_STOCK_HOME="$zip_stock" bash "$zip_dir/build-verifast.sh" verifast-26.10-zip
        zip_tools="$zip_tmp/verifast-26.10-zip"
    fi
    zip_run "$zip_logs/diff-rust.log" diff -qr "$zip_stock/bin/rust" "$zip_tools/bin/rust"
    if [[ ${CARGO_NET_OFFLINE:-} == true ]]; then flag=--frozen; fi
    zip_run "$zip_logs/safety-build.log" cargo build "$flag" --manifest-path "$zip_root/library/contracts/safety/Cargo.toml" --target-dir "$zip_tmp/safety-target"
    zip_safety="$zip_tmp/safety-target/debug/libsafety.so"
    [[ -f $zip_safety ]]
    zip_opts=(-verbose 1 -skip_specless_fns -extern_spec "iter=$zip_dir/verified/iter_ext.rsspec" -extern_spec "std=$zip_dir/verified/std_ext.rsspec")
    # Both frontends split -rustc_args on spaces. Resolve externs relative to our work directory.
    cd -- "$zip_tmp"
    zip_rust_args="--edition 2021 --extern safety=safety-target/debug/libsafety.so"
}

zip_vf_bodies() {
    local file=$1 lemma
    grep -Eq '^0 errors found \([1-9][0-9]* statements verified\)' "$file"
    zip_require "$file" "Verifying function 'iter::adapters::zip::$zip_hint'"
    zip_require "$file" "Verifying function 'iter::adapters::zip::$zip_fold'"
    zip_require "$file" "$zip_hint': Function prototype implementation check"
    zip_require "$file" "$zip_fold': Function prototype implementation check"
    for lemma in Zip_drop Zip_own_mono Zip_share_mono Zip_send Zip_sync Zip_share_full init_ref_Zip borrow_zip_for_hint open_shared_ref close_shared_ref acquire_zip_hint_borrow end_zip_hint_borrow finish_zip_batch own_hint_result opt_min_le_both; do
        grep -Eq "Verifying function '([^']*::)?${lemma}'" "$file" || { echo "Missing lemma $lemma in $file" >&2; return 1; }
    done
}

zip_positive() {
    zip_setup
    local mode args test
    for mode in on off; do
        args="$zip_rust_args -C debug-assertions=$mode"
        zip_run "$zip_logs/rustc-$mode.log" rustc --edition=2021 --crate-type=lib -Dwarnings --extern "safety=$zip_safety" -C "debug-assertions=$mode" "$zip_dir/original/lib.rs" -o "$zip_tmp/original-$mode.rlib"
        zip_run "$zip_logs/vf-$mode.log" "$zip_tools/bin/verifast" "${zip_opts[@]}" -ignore_unwind_paths -rustc_args "$args" "$zip_dir/verified/lib.rs"
        zip_vf_bodies "$zip_logs/vf-$mode.log"
        zip_run "$zip_logs/rc-$mode.log" "$zip_tools/bin/refinement-checker" --verbose 1 --rustc-args "$args" "$zip_dir/original/lib.rs" "$zip_dir/verified/lib.rs"
        grep -Fxq 'No refinement errors found' "$zip_logs/rc-$mode.log"
        grep -Fxq "Checking function body $zip_hint" "$zip_logs/rc-$mode.log"
        grep -Fxq "Checking function body ${zip_fold}__1" "$zip_logs/rc-$mode.log"
        zip_run "$zip_logs/smoke-vf-$mode.log" "$zip_tools/bin/verifast" "${zip_opts[@]}" -ignore_unwind_paths -rustc_args "$args --cfg zip_smoke" "$zip_dir/verified/lib.rs"
        zip_vf_bodies "$zip_logs/smoke-vf-$mode.log"
        zip_require "$zip_logs/smoke-vf-$mode.log" "Verifying function 'own_countdown_zip'"
        for test in finite multi_batch; do zip_require "$zip_logs/smoke-vf-$mode.log" "Verifying function 'iter::adapters::zip::smoke::$test'"; done
        zip_run "$zip_logs/smoke-build-$mode.log" rustc --edition=2021 --cfg zip_smoke --test -O -C "debug-assertions=$mode" --extern "safety=$zip_safety" "$zip_dir/verified/lib.rs" -o "$zip_tmp/smoke-$mode"
        zip_run "$zip_logs/smoke-native-$mode.log" timeout 15 "$zip_tmp/smoke-$mode"
        zip_require "$zip_logs/smoke-native-$mode.log" '4 passed; 0 failed'
        printf 'PASS whole crate, refinement and smoke (debug-assertions=%s)\n' "$mode"
    done
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then zip_positive; fi
