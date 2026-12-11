#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

proof_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo_root=$(cd -- "$proof_dir/../../../../.." && pwd -P)
library="$repo_root/library"
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT

check_prod_diff() {
    local dst=$1
    cp -a "$proof_dir/original" "$proof_dir/verified" "$dst/"
    diff -u "$dst/original/lib.rs" "$dst/verified/lib.rs"
    # The ghost modules contain declarations only. Rust sees the whole block as a comment.
    for ghost in "$dst"/verified/ghost/*.rsspec; do
        { printf '/*@\n'; cat -- "$ghost"; printf '@*/\n'; } >> "$dst/verified/node.rs"
    done
    for source in node.rs borrow.rs mem.rs; do
        diff -u "$dst/original/$source" "$library/alloc/src/collections/btree/$source"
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
        ' "$dst/verified/$source" > "$dst/stripped-$source"
        diff -u "$dst/original/$source" "$dst/stripped-$source"
    done

    local runtime="$library/contracts/safety/src/runtime.rs"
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
}

validate_inventory_file() {
    local inv="$proof_dir/inventory.tsv"
    if [[ ! -f "$inv" ]]; then
        printf 'Missing inventory file: %s\n' "$inv" >&2
        return 1
    fi
    awk -F'\t' '
        NR == 1 {
            if ($0 != "body\tsource\tstatus\tnotes") {
                print "Invalid inventory.tsv header: " $0 > "/dev/stderr"
                exit 1
            }
            next
        }
        NF != 4 {
            print "Line " NR ": expected 4 tab-separated columns, got " NF > "/dev/stderr"
            exit 1
        }
        $1 == "" || $4 == "" {
            print "Line " NR ": empty body or notes" > "/dev/stderr"
            exit 1
        }
        $2 != "borrow.rs" && $2 != "mem.rs" && $2 != "node.rs" {
            print "Line " NR ": unexpected source " $2 > "/dev/stderr"
            exit 1
        }
        $3 != "verified" {
            print "Line " NR ": expected status verified, got " $3 > "/dev/stderr"
            exit 1
        }
        seen[$1]++ {
            print "Line " NR ": duplicate body " $1 > "/dev/stderr"
            exit 1
        }
        { count[$2]++; total++ }
        END {
            if (total == 0) {
                print "Empty inventory.tsv" > "/dev/stderr"
                exit 1
            }
            printf "Inventory validated: %d bodies (borrow.rs=%d, mem.rs=%d, node.rs=%d, verified=%d)\n", \
                total, count["borrow.rs"] + 0, count["mem.rs"] + 0, count["node.rs"] + 0, total
        }
    ' "$inv"
}

run_updater_tests() {
    local sim="$work_dir/updater-sim"
    mkdir -p "$sim/library/alloc/src/collections/btree" \
             "$sim/library/contracts/safety/src" \
             "$sim/verifast-proofs/alloc/collections/btree" \
             "$sim/verifast-proofs/alloc/collections/linked_list.rs" \
             "$sim/verifast-proofs/alloc/collections/linked_list.rs-negative" \
             "$sim/verifast-proofs/alloc/raw_vec/mod.rs"

    cp "$library/alloc/src/collections/btree/"{node,borrow,mem}.rs "$sim/library/alloc/src/collections/btree/"
    cp "$library/contracts/safety/src/runtime.rs" "$sim/library/contracts/safety/src/"
    cp "$repo_root/verifast-proofs/patch-verifast-proofs.sh" "$sim/verifast-proofs/"
    cp -a "$proof_dir" "$sim/verifast-proofs/alloc/collections/btree/node.rs"
    if [[ -d "$repo_root/verifast-proofs/alloc/collections/btree/node.rs-negative" ]]; then
        cp -a "$repo_root/verifast-proofs/alloc/collections/btree/node.rs-negative" \
              "$sim/verifast-proofs/alloc/collections/btree/node.rs-negative"
    fi

    # Minimal stubs for unrelated proof directories so patch-verifast-proofs.sh runs fast and isolated.
    for stub_dir in \
        "$sim/verifast-proofs/alloc/collections/linked_list.rs" \
        "$sim/verifast-proofs/alloc/collections/linked_list.rs-negative" \
        "$sim/verifast-proofs/alloc/raw_vec/mod.rs"; do
        printf '#!/usr/bin/env bash\nexit 0\n' > "$stub_dir/update.sh"
        printf '#!/usr/bin/env bash\nexit 0\n' > "$stub_dir/verify.sh"
        chmod +x "$stub_dir/update.sh" "$stub_dir/verify.sh"
    done

    # Stub btree verify.sh inside the isolated simulation so patch-verifast-proofs.sh tests
    # focus on updater/rollback behavior rather than invoking a 4-minute VeriFast pass.
    cat > "$sim/verifast-proofs/alloc/collections/btree/node.rs/verify.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
[[ "${SIM_FAIL_POS_VERIFY:-0}" == "0" ]]
EOF
    chmod +x "$sim/verifast-proofs/alloc/collections/btree/node.rs/verify.sh"
    if [[ -d "$sim/verifast-proofs/alloc/collections/btree/node.rs-negative" ]]; then
        cat > "$sim/verifast-proofs/alloc/collections/btree/node.rs-negative/verify.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
[[ "${SIM_FAIL_NEG_VERIFY:-0}" == "0" ]]
EOF
        chmod +x "$sim/verifast-proofs/alloc/collections/btree/node.rs-negative/verify.sh"
    fi

    (
        cd -- "$sim"
        git init -q
        git config user.email "test@example.invalid"
        git config user.name "Updater Test"
        git add .
        git commit -q -m "baseline"

        # 1. Clean upstream benign edit -> update.sh merges cleanly & syncs original/node.rs.
        printf '\n// benign upstream comment\n' >> library/alloc/src/collections/btree/node.rs
        bash verifast-proofs/alloc/collections/btree/node.rs/update.sh
        diff -u library/alloc/src/collections/btree/node.rs \
                verifast-proofs/alloc/collections/btree/node.rs/original/node.rs
        grep -q '// benign upstream comment' verifast-proofs/alloc/collections/btree/node.rs/verified/node.rs
        git checkout -- .

        # 2. Dirty original/verified guard in update.sh must fail non-zero.
        printf '\n// dirty local edit\n' >> verifast-proofs/alloc/collections/btree/node.rs/verified/node.rs
        if bash verifast-proofs/alloc/collections/btree/node.rs/update.sh 2>/dev/null; then
            printf 'FAIL: update.sh succeeded on dirty verified/node.rs\n' >&2
            exit 1
        fi
        git checkout -- .

        # 3. Dirty directory guard in patch-verifast-proofs.sh must fail non-zero.
        printf '\n// dirty local edit\n' >> verifast-proofs/alloc/collections/btree/node.rs/verified/node.rs
        if VERIFAST_HOME="$sim" bash verifast-proofs/patch-verifast-proofs.sh >/dev/null 2>&1; then
            printf 'FAIL: patch-verifast-proofs.sh succeeded on dirty proof dir\n' >&2
            exit 1
        fi
        git checkout -- .

        # 4. Positive verification failure in patch-verifast-proofs.sh must roll back AND exit non-zero.
        printf '\n// upstream change for rollback test\n' >> library/alloc/src/collections/btree/node.rs
        if VERIFAST_HOME="$sim" SIM_FAIL_POS_VERIFY=1 bash verifast-proofs/patch-verifast-proofs.sh >/dev/null 2>&1; then
            printf 'FAIL: patch-verifast-proofs.sh masked positive verify failure\n' >&2
            exit 1
        fi
        if ! git diff --quiet -- verifast-proofs/alloc/collections/btree; then
            printf 'FAIL: patch-verifast-proofs.sh left dirty btree proof dir after failure\n' >&2
            exit 1
        fi

        # 5. Negative verification failure must roll back BOTH positive and negative btree dirs AND exit non-zero.
        if [[ -d verifast-proofs/alloc/collections/btree/node.rs-negative ]]; then
            if VERIFAST_HOME="$sim" SIM_FAIL_NEG_VERIFY=1 bash verifast-proofs/patch-verifast-proofs.sh >/dev/null 2>&1; then
                printf 'FAIL: patch-verifast-proofs.sh masked negative verify failure\n' >&2
                exit 1
            fi
            if ! git diff --quiet -- verifast-proofs/alloc/collections/btree; then
                printf 'FAIL: patch-verifast-proofs.sh did not atomically roll back both btree proof dirs\n' >&2
                exit 1
            fi
        fi

        # 6. Happy path of patch-verifast-proofs.sh succeeds and leaves synced tree.
        VERIFAST_HOME="$sim" bash verifast-proofs/patch-verifast-proofs.sh >/dev/null 2>&1
        diff -u library/alloc/src/collections/btree/node.rs \
                verifast-proofs/alloc/collections/btree/node.rs/original/node.rs
    )
    printf 'Updater tests PASSED (6/6 checks)\n'
}

case ${1:-} in
    --ci)
        bash "$proof_dir/verifast-patches/build.sh" "$work_dir/tool"
        VERIFAST_HOME="$work_dir/tool" bash "$proof_dir/verify.sh"
        exit
        ;;
    --inventory)
        validate_inventory_file
        cat "$proof_dir/inventory.tsv"
        exit
        ;;
    --check-prod-diff)
        check_prod_diff "$work_dir"
        validate_inventory_file
        printf 'Production diff, ghost-strip byte identity, safety runtime passthrough, and inventory checks PASSED\n'
        exit
        ;;
    --test-updater)
        run_updater_tests
        exit
        ;;
    '') ;;
    *) printf 'Usage: %s [--ci | --inventory | --check-prod-diff | --test-updater]\n' "$0" >&2; exit 2 ;;
esac

: "${VERIFAST_HOME:?Set VERIFAST_HOME to the pinned tool built by verifast-patches/build.sh}"
tool=$(cd -- "$VERIFAST_HOME/bin" && pwd -P)
export LD_LIBRARY_PATH="$tool${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

cd -- "$work_dir"
check_prod_diff "$work_dir"
validate_inventory_file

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
    tail -n +2 "$proof_dir/inventory.tsv" | cut -f1 | sort -u > inventory-bodies.txt

    comm -12 expected.txt proved.txt > verified-batch-1.txt
    printf 'VeriFast checked %s of %s Batch 1 bodies\n' \
        "$(wc -l < verified-batch-1.txt)" "$(wc -l < expected.txt)"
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
        comm -12 exported.txt proved.txt > proved-exported.txt
        if ! diff -u inventory-bodies.txt exported.txt >&2; then
            printf 'inventory.tsv drifted from exported MIR bodies\n' >&2
            return 1
        fi
        if ! diff -u inventory-bodies.txt proved-exported.txt >&2; then
            printf 'inventory.tsv drifted from proved exported MIR bodies\n' >&2
            return 1
        fi
        printf 'Inventory 1-to-1 match: %s/%s exported & proved MIR bodies\n' \
            "$(wc -l < inventory-bodies.txt)" "$(wc -l < exported.txt)"
    fi
    [[ ! -s missing.txt ]]
}

verify_callers() {
    local debug=$1
    local caller_dir="$work_dir/callers-$debug"
    mkdir -p "$caller_dir"
    cp -a "$work_dir/verified" "$caller_dir/verified"
    cp "$proof_dir/callers/split_root_callers.rs" "$caller_dir/verified/split_root_callers.rs"
    sed -i '$s/^}$/    mod split_root_callers;\n}/' "$caller_dir/verified/lib.rs"

    local l_drop1 l_fin l_drop2
    l_drop1=$(grep -n 'lem cursor_sr_drop_lem' "$caller_dir/verified/split_root_callers.rs" | cut -d: -f1)
    l_fin=$(grep -n 'lem finish_new_root_push' "$caller_dir/verified/split_root_callers.rs" | cut -d: -f1)
    l_drop2=$(grep -n 'lem entry_sr_drop_lem' "$caller_dir/verified/split_root_callers.rs" | cut -d: -f1)
    local -a closure_starts
    mapfile -t closure_starts < <(grep -n 'fn_once_contract' "$caller_dir/verified/split_root_callers.rs" | cut -d: -f1)
    if [[ ${#closure_starts[@]} -ne 3 ]]; then
        printf 'Expected 3 fn_once_contract caller closures, found %d\n' "${#closure_starts[@]}" >&2
        return 1
    fi

    local rust_args="--edition=2024 -C panic=unwind -C debug-assertions=$debug --crate-name ch4_btree --extern safety=$work_dir/libsafety.so"
    rust_args+=' --vf-rust-mir-exporter:preserve-overflow-checks --vf-rust-mir-exporter:closure-specs'

    local caller_log="$caller_dir/callers-all.log"
    : > "$caller_log"
    local ln step_log
    for ln in "$l_drop1" "$l_fin" "$l_drop2" "${closure_starts[@]}"; do
        step_log="$caller_dir/caller-$ln.log"
        # Scoped -allow_dead_code is required ONLY for -focus slices (never used on main 131/131 run).
        if ! (cd -- "$caller_dir" && "$tool/verifast" -target Linux64 -verbose 1 -allow_dead_code \
                -rust_local_drop -rust_restricted_contracts \
                -focus "verified/./split_root_callers.rs:$ln" \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$rust_args" \
                verified/lib.rs > "$step_log" 2>&1); then
            grep -n -C 3 -E 'error:|warning:' "$step_log" | tail -n 40 >&2 || tail -n 35 "$step_log" >&2
            return 1
        fi
        if grep -Ei 'inconsisten(t|cy).*axiom|axiom.*inconsisten(t|cy)|Detected an inconsistency' "$step_log" >&2; then
            return 1
        fi
        if ! grep -Eq '^0 errors found \([0-9]+ statements verified\)' "$step_log"; then
            printf 'Caller focus line %s did not report 0 errors found\n' "$ln" >&2
            return 1
        fi
        cat "$step_log" >> "$caller_log"
    done

    local verified_items
    verified_items=$(sed -n "s/.*: Verifying function '\(.*\)'$/\1/p" "$caller_log" | sort -u)
    local req_pat
    for req_pat in \
        'cursor_sr_drop_lem' \
        'finish_new_root_push' \
        'entry_sr_drop_lem' \
        'insert_after_unchecked' \
        'insert_after_unchecked::\{closure#0\}' \
        'insert_before_unchecked' \
        'insert_before_unchecked::\{closure#0\}' \
        'insert_entry' \
        'insert_entry::\{closure#0\}' \
        '__fn_once_pack' \
        '__fn_once_drop_check' \
        '__fn_once_call_check'; do
        if ! printf '%s\n' "$verified_items" | grep -Eq "$req_pat"; then
            printf 'Missing expected caller verification target matching %s\n' "$req_pat" >&2
            return 1
        fi
    done
    local n_pack n_drop n_call
    n_pack=$(printf '%s\n' "$verified_items" | grep -c '__fn_once_pack')
    n_drop=$(printf '%s\n' "$verified_items" | grep -c '__fn_once_drop_check')
    n_call=$(printf '%s\n' "$verified_items" | grep -c '__fn_once_call_check')
    if [[ "$n_pack" -ne 3 || "$n_drop" -ne 3 || "$n_call" -ne 3 ]]; then
        printf 'Expected 3 each of fn_once_{pack,drop_check,call_check}, got %d/%d/%d\n' \
            "$n_pack" "$n_drop" "$n_call" >&2
        return 1
    fi
    printf 'Caller proofs (debug=%s): verified %d items (3 real callers + 3 closures + 9 fn_once bridge checks + 3 lemmas)\n' \
        "$debug" "$(printf '%s\n' "$verified_items" | wc -l)"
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
    if ! verify_callers "$debug"; then
        status=1
    fi
done
exit "$status"
