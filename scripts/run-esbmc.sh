#!/bin/bash

set -eu

##############
# PARAMETERS #
##############
target=$1/kani_verify_std/target/x86_64-unknown-linux-gnu/debug
harness_list=$2
timeout_secs=120

# ESBMC reads CBMC goto binaries directly since v8.4, so Kani's output needs no conversion.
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
# goto_file names the symbol table; ESBMC reads the linked binary beside it.
jq -r '.proof_harnesses[] | [.pretty_name, .mangled_name, (.goto_file | sub("\\.symtab\\.out$"; ".out"))] | @tsv' \
    "${metadata[@]}" \
    | sort -u > "$work/harnesses.tsv"
grep -v '^#' "$harness_list" | sed '/^$/d' | sort -u > "$work/wanted.txt"

awk -F'\t' 'NR == FNR { wanted[$0]; next } $1 in wanted' \
    "$work/wanted.txt" "$work/harnesses.tsv" > "$work/selected.tsv"
cut -f1 "$work/selected.tsv" | sort -u | comm -23 "$work/wanted.txt" - > "$work/missing.txt"
while IFS= read -r name; do
    echo "::warning::Harness listed in $harness_list not found: $name"
done < "$work/missing.txt"

checked=$(wc -l < "$work/selected.tsv")
if [ "$checked" -eq 0 ]; then
    echo "No harness listed in $harness_list was found"
    exit 1
fi
echo "Checking $checked harnesses with $(nproc) jobs, ${timeout_secs}s each"

check() {
    local name=$1 entry=$2 binary=$3 log
    log=$(mktemp "$work/log.XXXXXX")
    # A failed reachability_check or cover means "reachable" or "satisfiable", not a bug.
    if timeout "$timeout_secs" "$esbmc" --binary "$binary" --function "$entry" \
        --ignore-property-class reachability_check --ignore-property-class cover \
        < /dev/null > "$log" 2>&1 && grep -q '^VERIFICATION SUCCESSFUL' "$log"; then
        echo "PASS $name"
        rm -f "$log"
    else
        echo "FAIL $name"
        mv "$log" "$work/failed.$entry.log"
    fi
}
export -f check
export esbmc timeout_secs work

tr '\t\n' '\0\0' < "$work/selected.tsv" | xargs -0 -n 3 -P "$(nproc)" bash -c 'check "$@"' _

failed=("$work"/failed.*.log)
if [ ${#failed[@]} -gt 0 ]; then
    for log in "${failed[@]}"; do
        echo "::group::${log##*/}"
        cat "$log"
        echo "::endgroup::"
    done
    echo "ESBMC did not verify ${#failed[@]} of $checked harnesses"
    exit 1
fi
echo "ESBMC verified all $checked harnesses"
