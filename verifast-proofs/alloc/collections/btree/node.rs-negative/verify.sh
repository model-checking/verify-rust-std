#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

neg_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
pos_dir=$(cd -- "$neg_dir/../node.rs" && pwd -P)
library=$(cd -- "$neg_dir/../../../../../library" && pwd -P)
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT

case ${1:-} in
    --ci)
        bash "$pos_dir/verifast-patches/build.sh" "$work_dir/tool"
        VERIFAST_HOME="$work_dir/tool" bash "$neg_dir/verify.sh"
        exit
        ;;
    '') ;;
    *) printf 'Usage: %s [--ci]\n' "$0" >&2; exit 2 ;;
esac

: "${VERIFAST_HOME:?Set VERIFAST_HOME to the pinned tool built by ../node.rs/verifast-patches/build.sh}"
tool=$(cd -- "$VERIFAST_HOME/bin" && pwd -P)
export LD_LIBRARY_PATH="$tool${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# Ensure ../node.rs/original is up to date with library/ before running negative tests.
for source in node.rs borrow.rs mem.rs; do
    if ! diff -u "$pos_dir/original/$source" "$library/alloc/src/collections/btree/$source"; then
        printf '::error title=Please run verifast-proofs/patch-verifast-proofs.sh::btree/node.rs original/%s is out of date.\n' "$source" >&2
        exit 1
    fi
done

cd -- "$work_dir"
rustc +nightly-2026-09-25 --edition=2024 --crate-name safety --crate-type proc-macro \
    "$pos_dir/safety.rs" -o libsafety.so

mkdir specs
cp -a "$tool/rust/." specs/
cp "$pos_dir/specs/"*.rsspec specs/
for overlay in "$pos_dir/specs/"*.patch; do
    patch --batch --forward --fuzz=0 -s -d specs -p1 < "$overlay"
done

# Prepare clean baseline copy once for fast positive control checks.
mkdir baseline
cp -a "$pos_dir/original" "$pos_dir/verified" baseline/
for ghost in baseline/verified/ghost/*.rsspec; do
    { printf '/*@\n'; cat -- "$ghost"; printf '@*/\n'; } >> baseline/verified/node.rs
done

rust_args="--edition=2024 -C panic=unwind -C debug-assertions=on --crate-name ch4_btree --extern safety=$work_dir/libsafety.so"
rust_args+=' --vf-rust-mir-exporter:preserve-overflow-checks --vf-rust-mir-exporter:closure-specs'

find_unique_line() {
    local file=$1 anchor=$2
    local matches
    matches=$(grep -n -F -- "$anchor" "$file" | cut -d: -f1)
    local count
    count=$(printf '%s\n' "$matches" | sed '/^$/d' | wc -l)
    if [[ "$count" -ne 1 ]]; then
        printf 'Anchor %s matched %d lines in %s (expected 1)\n' "$anchor" "$count" "$file" >&2
        return 1
    fi
    printf '%s\n' "$matches"
}

# Positive control for refinement-checker once before running refinement cases.
if ! (cd baseline && "$tool/refinement-checker" --check-unwind --verbose 1 --rustc-args "$rust_args" \
        original/lib.rs verified/lib.rs > "$work_dir/pos-refinement.log" 2>&1); then
    printf 'Positive control FAILED for refinement-checker\n' >&2
    tail -n 30 "$work_dir/pos-refinement.log" >&2
    exit 1
fi

total=0
passed=0
while IFS=$'\t' read -r id engine target_file focus_anchor expected_regex description; do
    [[ "$id" == "id" || -z "$id" ]] && continue
    total=$((total + 1))
    patch_file="$neg_dir/cases/$id.patch"
    if [[ ! -f "$patch_file" ]]; then
        printf '[FAIL] %s: missing patch %s\n' "$id" "$patch_file" >&2
        exit 1
    fi

    case_dir="$work_dir/case-$id"
    mkdir -p "$case_dir"
    cp -a "$pos_dir/original" "$pos_dir/verified" "$case_dir/"

    # Step 1: Positive control on baseline target before mutation.
    if [[ "$engine" == "verifast" ]]; then
        pos_ln=$(find_unique_line "baseline/$target_file" "$focus_anchor")
        focus_rel="verified/./${target_file#verified/}:$pos_ln"
        if ! (cd baseline && "$tool/verifast" -target Linux64 -verbose 1 -allow_dead_code \
                -rust_local_drop -rust_restricted_contracts \
                -focus "$focus_rel" \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$rust_args" \
                verified/lib.rs > "$case_dir/pos.log" 2>&1); then
            printf '[FAIL] %s: positive control failed before mutation!\n' "$id" >&2
            tail -n 25 "$case_dir/pos.log" >&2
            exit 1
        fi
        if ! grep -Eq '^0 errors found \([0-9]+ statements verified\)' "$case_dir/pos.log"; then
            printf '[FAIL] %s: positive control did not report 0 errors found\n' "$id" >&2
            exit 1
        fi
    fi

    # Step 2: Apply mutant patch & verify non-empty diff.
    git -C "$case_dir" apply "$patch_file"
    if diff -q "$pos_dir/$target_file" "$case_dir/$target_file" >/dev/null 2>&1; then
        printf '[FAIL] %s: patch produced empty diff on %s\n' "$id" "$target_file" >&2
        exit 1
    fi
    for ghost in "$case_dir"/verified/ghost/*.rsspec; do
        { printf '/*@\n'; cat -- "$ghost"; printf '@*/\n'; } >> "$case_dir/verified/node.rs"
    done

    # Step 3: rustc compile guard (ensures mutant is valid Rust, not a syntax/type error).
    if ! (cd "$case_dir" && rustc +nightly-2026-09-25 --edition=2024 --crate-name ch4_btree \
            --crate-type lib --cap-lints allow --extern "safety=$work_dir/libsafety.so" \
            -o "$case_dir/libch4_btree.rlib" verified/lib.rs > "$case_dir/rustc.log" 2>&1); then
        printf '[FAIL] %s: mutated code failed rustc compile guard!\n' "$id" >&2
        cat "$case_dir/rustc.log" >&2
        exit 1
    fi

    # Step 4: Run expected verification engine and assert non-zero exit + diagnostic match.
    if [[ "$engine" == "verifast" ]]; then
        mut_ln=$(find_unique_line "$case_dir/$target_file" "$focus_anchor")
        focus_rel="verified/./${target_file#verified/}:$mut_ln"
        if (cd "$case_dir" && "$tool/verifast" -target Linux64 -verbose 1 -allow_dead_code \
                -rust_local_drop -rust_restricted_contracts \
                -focus "$focus_rel" \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$rust_args" \
                verified/lib.rs > "$case_dir/neg.log" 2>&1); then
            printf '[FAIL] %s: VeriFast UNEXPECTEDLY ACCEPTED mutant (%s)!\n' "$id" "$description" >&2
            tail -n 25 "$case_dir/neg.log" >&2
            exit 1
        fi
    elif [[ "$engine" == "refinement-checker" ]]; then
        if (cd "$case_dir" && "$tool/refinement-checker" --check-unwind --verbose 1 \
                --rustc-args "$rust_args" original/lib.rs verified/lib.rs > "$case_dir/neg.log" 2>&1); then
            printf '[FAIL] %s: refinement-checker UNEXPECTEDLY ACCEPTED mutant (%s)!\n' "$id" "$description" >&2
            tail -n 25 "$case_dir/neg.log" >&2
            exit 1
        fi
    else
        printf '[FAIL] %s: unknown engine %s\n' "$id" "$engine" >&2
        exit 1
    fi

    if ! grep -Eq "$expected_regex" "$case_dir/neg.log"; then
        printf '[FAIL] %s: rejected, but output did not match regex /%s/\n' "$id" "$expected_regex" >&2
        tail -n 25 "$case_dir/neg.log" >&2
        exit 1
    fi

    diag=$(grep -Em 1 "$expected_regex" "$case_dir/neg.log" | tr -d '\r')
    printf '[PASS] %s (%s): %s\n       diag: %s\n' "$id" "$engine" "$description" "$diag"
    passed=$((passed + 1))
done < "$neg_dir/cases.tsv"

printf 'Negative suite PASSED: %d/%d mutants rejected cleanly\n' "$passed" "$total"
