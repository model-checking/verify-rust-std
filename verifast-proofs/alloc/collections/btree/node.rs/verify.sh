#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

proof_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
library=$(cd -- "$proof_dir/../../../../../library" && pwd -P)
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT

case ${1:-} in
    --ci)
        bash "$proof_dir/verifast-patches/build.sh" "$work_dir/tool"
        VERIFAST_HOME="$work_dir/tool" bash "$proof_dir/verify.sh"
        exit
        ;;
    '') ;;
    *) printf 'Usage: %s [--ci]\n' "$0" >&2; exit 2 ;;
esac

: "${VERIFAST_HOME:?Set VERIFAST_HOME to the pinned tool built by verifast-patches/build.sh}"
tool=$(cd -- "$VERIFAST_HOME/bin" && pwd -P)
export LD_LIBRARY_PATH="$tool${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

cd -- "$work_dir"
cp -a "$proof_dir/original" "$proof_dir/verified" .
diff -u original/lib.rs verified/lib.rs
# The ghost modules contain declarations only. Rust sees the whole block as a comment.
for ghost in verified/ghost/*.rsspec; do
    { printf '/*@\n'; cat -- "$ghost"; printf '@*/\n'; } >> verified/node.rs
done
for source in node.rs borrow.rs mem.rs; do
    diff -u "original/$source" "$library/alloc/src/collections/btree/$source"
    # Strip inserted ghost-only lines and inline ghost blocks, preserving the other bytes.
    awk '
        {
            line = $0
            if (!block && line ~ /^[ \t]*\/\/[@~]/) next
            if (!block) { kept = ""; annotation = 0 }
            for (;;) {
                if (block) {
                    end = index(line, "@*/")
                    if (!end) next
                    line = substr(line, end + 3)
                    block = 0
                }
                start = index(line, "/*@")
                if (!start) break
                kept = kept substr(line, 1, start - 1)
                annotation = 1
                line = substr(line, start + 3)
                block = 1
            }
            sub(/\/\/~allow_dead_code$/, "", line)
            if (!annotation || kept line ~ /[^ \t]/) print kept line
        }
        END { if (block) exit 1 }
    ' "verified/$source" > "stripped-$source"
    diff -u "original/$source" "stripped-$source"
done

runtime="$library/contracts/safety/src/runtime.rs"
if ! awk '
    /^pub\(crate\) fn (requires|ensures|loop_invariant)\(/ {
        operation = $3
        sub(/\(.*/, "", operation)
        item = operation == "loop_invariant" ? "stmt_stream" : "item"
        if ($0 !~ /->[[:space:]]*TokenStream[[:space:]]*\{[[:space:]]*$/) exit 1
        if (!getline || $0 !~ "^[[:space:]]*" item "[[:space:]]*$") exit 1
        if (!getline || $0 !~ /^}[[:space:]]*$/) exit 1
        seen[operation]++
    }
    END { if (seen["requires"] != 1 || seen["ensures"] != 1 || seen["loop_invariant"] != 1) exit 1 }
' "$runtime"; then
    printf '%s must still pass its input tokens through unchanged\n' "$runtime" >&2
    exit 1
fi

rustc +nightly-2026-09-25 --edition=2024 --crate-name safety --crate-type proc-macro \
    "$proof_dir/safety.rs" -o libsafety.so

# Install the project specs in a disposable copy of the pinned stock tree.
mkdir specs
cp -a "$tool/rust/." specs/
cp "$proof_dir/specs/"*.rsspec specs/
for overlay in "$proof_dir/specs/"*.patch; do
    patch --batch --forward --fuzz=0 -s -d specs -p1 < "$overlay"
done

report_coverage() {
    local vf_log=$1 refinement_log=$2 refinement_ok=$3
    sed -n "s/.*: Verifying function '\(.*\)'$/\1/p" "$vf_log" |
        sed -E "s/^btree::(borrow|mem|node)::</</; s/'[a-zA-Z0-9_]+/'_/g" | sort -u > proved.txt
    sort -u "$proof_dir/batch-1.txt" > expected.txt
    comm -12 expected.txt proved.txt > verified-batch-1.txt
    printf 'VeriFast checked %s of %s Batch 1 bodies\n' \
        "$(wc -l < verified-batch-1.txt)" "$(wc -l < expected.txt)"
    cat verified-batch-1.txt
    comm -23 expected.txt proved.txt > missing.txt
    if [[ -s missing.txt ]]; then
        printf 'Missing Batch 1 proofs\n' >&2
        cat missing.txt >&2
    fi
    if "$refinement_ok"; then
        sed -n 's/^Checking function body //p' "$refinement_log" | sort -u > exported.txt
        comm -23 expected.txt exported.txt > missing-mir.txt
        if [[ -s missing-mir.txt ]]; then
            printf 'Missing Batch 1 MIR bodies\n' >&2
            cat missing-mir.txt >&2
            return 1
        fi
        comm -23 exported.txt proved.txt > unproved.txt
        printf 'VeriFast verified %s of %s exported MIR bodies\n' \
            "$(comm -12 exported.txt proved.txt | wc -l)" "$(wc -l < exported.txt)"
        if [[ -s unproved.txt ]]; then
            printf 'Unproved exported MIR bodies:\n' >&2
            cat unproved.txt >&2
            return 1
        fi
    fi
    [[ ! -s missing.txt ]]
}

status=0
for debug in on off; do
    printf 'Running with debug-assertions=%s\n' "$debug"
    rust_args="--edition=2024 -C panic=unwind -C debug-assertions=$debug --crate-name ch4_btree --extern safety=libsafety.so"
    rust_args+=' --vf-rust-mir-exporter:preserve-overflow-checks --vf-rust-mir-exporter:closure-specs'
    vf_log="verifast-$debug.log"
    refinement_log="refinement-$debug.log"
    vf_ok=true
    refinement_ok=true
    if ! "$tool/verifast" -target Linux64 -verbose 1 -rust_local_drop -rust_restricted_contracts \
        -rust_spec_dir "$PWD/specs" -rustc_args "$rust_args" verified/lib.rs > "$vf_log" 2>&1; then
        grep -n -C 3 -E 'error:|warning:' "$vf_log" | tail -n 40 >&2 || tail -n 35 "$vf_log" >&2
        vf_ok=false
    fi
    if grep -Ei 'inconsisten(t|cy).*axiom|axiom.*inconsisten(t|cy)|Detected an inconsistency' "$vf_log" >&2; then
        vf_ok=false
    fi
    if ! "$tool/refinement-checker" --check-unwind --verbose 1 --rustc-args "$rust_args" \
        original/lib.rs verified/lib.rs > "$refinement_log" 2>&1; then
        tail -n 35 "$refinement_log" >&2
        refinement_ok=false
    fi
    if "$vf_ok"; then
        grep -E '^0 errors found \([0-9]+ statements verified\)' "$vf_log"
    fi
    if "$refinement_ok"; then
        printf 'Strict refinement checked %s MIR bodies\n' "$(grep -c '^Checking function body ' "$refinement_log")"
    fi
    if ! "$vf_ok" || ! report_coverage "$vf_log" "$refinement_log" "$refinement_ok"; then
        status=1
    fi
    if ! "$refinement_ok"; then status=1; fi
done
exit "$status"
