#!/bin/bash

set -euo pipefail

##############
# PARAMETERS #
##############
target=$1/kani_verify_std/target/x86_64-unknown-linux-gnu/debug
config=${2:-tool_config/esbmc.toml}

if [ ! -d "$target" ]; then
    echo "Kani build directory not found: $target" >&2
    exit 1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

read -r version timeout_secs min_harnesses min_should_panic kani_commit < <(python3 -I -c '
import sys, tomllib
with open(sys.argv[1], "rb") as f:
    config = tomllib.load(f)
for kind, patterns in (("include", config["harnesses"]["include"]),
                       ("exclude", [e["pattern"] for e in config["harnesses"].get("exclude", [])])):
    with open(f"{sys.argv[2]}/{kind}.txt", "w") as f:
        f.writelines(p + "\n" for p in patterns)
e = config["esbmc"]
print(e["version"], e["timeout_secs"], e["min_harnesses"], e["min_should_panic"], e["kani_commit"])
' "$config" "$work")

# ESBMC reads CBMC goto binaries directly since v8.4.
esbmc_url=https://github.com/esbmc/esbmc/releases/download/$version/esbmc-linux.zip
esbmc=esbmc/$version/release/bin/esbmc

##########
# SCRIPT #
##########

echo "Checking contracts with ESBMC $version"

if [ ! -x "$esbmc" ]; then
    echo "ESBMC not found. Downloading..."
    mkdir -p "esbmc/$version"
    wget -q -O "esbmc/$version/esbmc-linux.zip" "$esbmc_url"
    unzip -q -o "esbmc/$version/esbmc-linux.zip" -d "esbmc/$version"
    chmod +x "$esbmc"
fi

# Kani's metadata maps each harness name to its entry point and goto binary.
# Cargo may place it in debug/deps or per-package debug/build/PKG/HASH/out directories.
shopt -s nullglob
metadata=("$target"/deps/*.kani-metadata.json "$target"/build/*/*/out/*.kani-metadata.json)
if [ ${#metadata[@]} -eq 0 ]; then
    echo "No Kani metadata found in $target" >&2
    exit 1
fi
# goto_file names the symbol table; the linked binary is beside it. "-" marks an absent field.
jq -r '.proof_harnesses[]
        | [.pretty_name, .mangled_name,
        (.goto_file | sub("\\.symtab\\.out$"; ".out")),
        (.contract.contracted_function_name // "-"), (.contract.recursion_tracker // "-"),
        (if .has_loop_contracts then "loop" else "-" end),
        (if .attributes.should_panic then "should_panic" else "-" end)] | @tsv' \
    "${metadata[@]}" \
    | sort -u > "$work/harnesses.tsv"

# A pattern that matches no harness is reported: it may hide a renamed harness.
awk -F'\t' -v unused="$work/unused.txt" '
    FILENAME ~ /include\.txt$/ { inc[++ni] = $0; next }
    FILENAME ~ /exclude\.txt$/ { exc[++ne] = $0; next }
    {
        excluded = included = 0
        for (i = 1; i <= ne; i++) if ($1 ~ exc[i]) { exc_used[i]; excluded = 1 }
        for (i = 1; i <= ni; i++) if ($1 ~ inc[i]) { inc_used[i]; included = 1 }
        if (included && !excluded) print
    }
    END {
        printf "" > unused
        for (i = 1; i <= ni; i++) if (!(i in inc_used)) print inc[i] > unused
        for (i = 1; i <= ne; i++) if (!(i in exc_used)) print exc[i] > unused
    }' "$work/include.txt" "$work/exclude.txt" "$work/harnesses.tsv" > "$work/selected.tsv"
while IFS= read -r pattern; do
    echo "::warning::Pattern in $config matches no harness: $pattern"
done < "$work/unused.txt"

kani_pinned=$(sed -n 's/^commit *= *"\(.*\)"/\1/p' tool_config/kani-version.toml)
if [ "$kani_pinned" != "$kani_commit" ]; then
    echo "::warning::instrument() follows Kani $kani_commit but Kani $kani_pinned is pinned: compare call_goto_instrument.rs and update kani_commit in $config"
fi

checked=$(wc -l < "$work/selected.tsv")
panics=$(awk -F'\t' '$7 == "should_panic"' "$work/selected.tsv" | wc -l)
regular=$((checked - panics))
if [ "$regular" -lt "$min_harnesses" ]; then
    echo "Only $regular harnesses match $config, fewer than min_harnesses = $min_harnesses"
    exit 1
fi
if [ "$panics" -lt "$min_should_panic" ]; then
    echo "Only $panics should_panic harnesses match $config, fewer than min_should_panic = $min_should_panic"
    exit 1
fi
echo "Checking $checked harnesses ($panics should_panic) with $(nproc) jobs, ${timeout_secs}s each"

# Kani's per-harness steps after codegen (kani-driver/src/call_goto_instrument.rs at kani_commit),
# which --only-codegen skips: among them, --dfcc enforces the contract's modifies clause.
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

# Runs ESBMC on the harness in check()'s $dir, appends its output to the log and prints the verdict.
verdict() {
    # A failed reachability_check or cover means "reachable" or "satisfiable", not a bug.
    timeout "$timeout_secs" "$esbmc" --binary "$dir/h.out" --function "$entry" \
        --ignore-property-class reachability_check --ignore-property-class cover "$@" \
        < /dev/null >> "$dir/log" 2>&1
    sed -n 's/^VERIFICATION //p' "$dir/log" | tail -n 1
}

check() {
    local name=$1 entry=$2 binary=$3 start=${EPOCHREALTIME/,/.} dir secs result=FAIL line
    dir=$(mktemp -d "$work/h.XXXXXX")
    cp "$binary" "$dir/h.out"
    if instrument "$entry" "$dir/h.out" "$4" "$5" "$6" > "$dir/log" 2>&1; then
        if [ "$7" = - ]; then
            [ "$(verdict)" = SUCCESSFUL ] && result=PASS
        # ESBMC's usual strategy must find the violation; --should-panic then applies Kani's rule:
        # a panic is reachable and no other assertion fails.
        elif [ "$(verdict)" = FAILED ] && [ "$(verdict --should-panic)" = SUCCESSFUL ]; then
            result=PASS
        fi
    fi
    [ "$result" = PASS ] || mv "$dir/log" "$work/failed.$entry.log"
    secs=$(awk -v a="$start" -v b="${EPOCHREALTIME/,/.}" 'BEGIN { printf "%.1f", b - a }')
    line=$(printf '%s %6ss %s' "$result" "$secs" "$name")
    echo "$line"
    echo "$line" >> "$work/times.tsv"
    rm -rf "$dir"
}
export -f instrument verdict check
export esbmc timeout_secs work

tr '\t\n' '\0\0' < "$work/selected.tsv" | xargs -0 -n 7 -P "$(nproc)" bash -c 'check "$@"' _

echo "Slowest harnesses:"
# sed, not head: head closing the pipe early would SIGPIPE sort and trip pipefail.
sort -k2,2rn "$work/times.tsv" | sed -n '1,10p'

failed=("$work"/failed.*.log)
for log in "${failed[@]}"; do
    echo "::group::${log##*/}"
    cat "$log"
    echo "::endgroup::"
done
if [ ${#failed[@]} -gt 0 ]; then
    echo "ESBMC did not verify ${#failed[@]} of $checked harnesses"
    exit 1
fi
echo "ESBMC verified all $regular harnesses and found the panic in all $panics should_panic harnesses"
