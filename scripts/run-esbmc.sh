#!/bin/bash

set -eu

##############
# PARAMETERS #
##############
target=$1/kani_verify_std/target/x86_64-unknown-linux-gnu/debug
harness_list=$2
timeout_secs=120

# ESBMC reads CBMC goto binaries directly since v8.4.
esbmc_url=https://github.com/esbmc/esbmc/releases/download/v8.9/esbmc-linux.zip
esbmc=esbmc/release/bin/esbmc

if [ ! -d "$target" ]; then
    echo "Kani build directory not found: $target" >&2
    exit 1
fi

##########
# SCRIPT #
##########

echo "Checking contracts with ESBMC"

if [ ! -x "$esbmc" ]; then
    echo "ESBMC not found. Downloading..."
    mkdir -p esbmc
    wget -q -O esbmc/esbmc-linux.zip $esbmc_url
    unzip -q -o esbmc/esbmc-linux.zip -d esbmc
    chmod +x "$esbmc"
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Kani's metadata maps each harness name to its entry point and goto binary.
# Cargo may place it in debug/deps or per-package debug/build/PKG/HASH/out directories.
shopt -s nullglob
metadata=("$target"/deps/*.kani-metadata.json "$target"/build/*/*/out/*.kani-metadata.json)
if [ ${#metadata[@]} -eq 0 ]; then
    echo "No Kani metadata found in $target" >&2
    exit 1
fi
# goto_file names the symbol table; the linked binary is beside it. "-" marks an absent field.
jq -r '.proof_harnesses[] | [.pretty_name, .mangled_name,
        (.goto_file | sub("\\.symtab\\.out$"; ".out")),
        (.contract.contracted_function_name // "-"), (.contract.recursion_tracker // "-"),
        (if .has_loop_contracts then "loop" else "-" end)] | @tsv' \
    "${metadata[@]}" \
    | sort -u > "$work/harnesses.tsv"
grep -v '^#' "$harness_list" | sed '/^$/d' | sort -u > "$work/wanted.txt"

awk -F'\t' 'NR == FNR { wanted[$0]; next } $1 in wanted' \
    "$work/wanted.txt" "$work/harnesses.tsv" > "$work/selected.tsv"
cut -f1 "$work/selected.tsv" | sort -u | comm -23 "$work/wanted.txt" - > "$work/missing.txt"

checked=$(wc -l < "$work/selected.tsv")
if [ "$checked" -eq 0 ]; then
    echo "No harness listed in $harness_list was found"
    exit 1
fi
echo "Checking $checked harnesses with $(nproc) jobs, ${timeout_secs}s each"

# Kani's per-harness steps after codegen (kani-driver/src/call_goto_instrument.rs), which
# --only-codegen skips: among them, --dfcc enforces the contract's modifies clause.
instrument() {
    local entry=$1 goto=$2 contract=$3 tracker=$4 loops=$5 dfcc=()
    goto-cc "$goto" --function "$entry" -o "$goto"
    if [ "$loops" != - ]; then
        dfcc+=(--apply-loop-contracts --loop-contracts-no-unwind
            --disable-loop-contracts-side-effect-check)
    fi
    if [ "$contract" != - ]; then
        dfcc+=(--enforce-contract "$contract")
        [ "$tracker" = - ] || dfcc+=(--nondet-static-exclude "$tracker")
    fi
    if [ ${#dfcc[@]} -gt 0 ]; then
        goto-instrument --dfcc "$entry" --no-malloc-may-fail "${dfcc[@]}" "$goto" "$goto"
    fi
    goto-instrument --add-library --no-malloc-may-fail "$goto" "$goto"
    goto-instrument --generate-function-body-options assert-false-assume-false \
        --generate-function-body '.*' --drop-unused-functions "$goto" "$goto"
    goto-instrument --ensure-one-backedge-per-target "$goto" "$goto"
}

check() {
    local name=$1 entry=$2 binary=$3 dir
    dir=$(mktemp -d "$work/h.XXXXXX")
    cp "$binary" "$dir/h.out"
    # A failed reachability_check or cover means "reachable" or "satisfiable", not a bug.
    if instrument "$entry" "$dir/h.out" "$4" "$5" "$6" > "$dir/log" 2>&1 &&
        timeout "$timeout_secs" "$esbmc" --binary "$dir/h.out" --function "$entry" \
            --ignore-property-class reachability_check --ignore-property-class cover \
            < /dev/null >> "$dir/log" 2>&1 && grep -q '^VERIFICATION SUCCESSFUL' "$dir/log"; then
        echo "PASS $name"
    else
        echo "FAIL $name"
        mv "$dir/log" "$work/failed.$entry.log"
    fi
    rm -rf "$dir"
}
export -f instrument check
export esbmc timeout_secs work

tr '\t\n' '\0\0' < "$work/selected.tsv" | xargs -0 -n 6 -P "$(nproc)" bash -c 'check "$@"' _

failed=("$work"/failed.*.log)
for log in "${failed[@]}"; do
    echo "::group::${log##*/}"
    cat "$log"
    echo "::endgroup::"
done
while IFS= read -r name; do
    echo "::error::Harness listed in $harness_list not found: $name"
done < "$work/missing.txt"
missing=$(wc -l < "$work/missing.txt")
if [ ${#failed[@]} -gt 0 ] || [ "$missing" -gt 0 ]; then
    echo "ESBMC did not verify ${#failed[@]} of $checked harnesses; $missing listed harnesses were not found"
    exit 1
fi
echo "ESBMC verified all $checked harnesses"
