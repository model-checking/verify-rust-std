#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

proof_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo_root=$(cd -- "$proof_dir/../../../../.." && pwd -P)
library="$repo_root/library"
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT

# Compare each insert_recursing arm through the end of its method. Ignore
# ghost blocks and ordinary line comments, including inline MIR proof hooks.
caller_tails() {
    awk '
        {
            line=$0
            out=""
            while (length(line)) {
                if (ghost) {
                    stop=index(line,"@*/")
                    if (!stop) { saved=saved out; next }
                    line=substr(line,stop+3)
                    ghost=0
                }
                start=index(line,"/*@")
                comment=index(line,"//")
                if (comment && (!start || comment<start)) {
                    out=out substr(line,1,comment-1)
                    break
                }
                if (!start) { out=out line; break }
                out=out substr(line,1,start-1)
                line=substr(line,start+3)
                ghost=1
                if (!length(line)) { saved=saved out; next }
            }
            # Keep prefixes of multi-line ghost blocks until the closing line.
            out=saved out
            saved=""
            if (out ~ /fn (insert_(after|before)_unchecked|insert_entry)\(/) {
                name=out
                sub(/^.*fn /,"",name)
                sub(/\(.*/,"",name)
                body=""
            }
            if (name=="") next
            gsub(/[[:space:]]/,"",out)
            body=body out
            if ($0 ~ /^    }[[:space:]]*$/) {
                if (index(body,".insert_recursing(")) {
                    anchor=(name=="insert_entry" ? "Some(handle)=>handle.insert_recursing(" : "lethandle=edge.insert_recursing(")
                    pos=index(body,anchor)
                    if (!pos || seen[name]++) exit 1
                    print name, substr(body,pos)
                }
                name=""
            }
        }
        END {
            if (ghost || !seen["insert_after_unchecked"] || !seen["insert_before_unchecked"] || !seen["insert_entry"]) exit 1
        }
    ' "$@"
}

check_caller_diff() {
    local dst=$1 prod="$library/alloc/src/collections/btree"
    caller_tails "$prod/map.rs" "$prod/map/entry.rs" > "$dst/production-tails"
    caller_tails "$proof_dir/callers/split_root_callers.rs" > "$dst/caller-tails"
    diff -u "$dst/production-tails" "$dst/caller-tails"
}

expected_caller_items() {
    local base=btree::split_root_callers method number
    local cursor="btree::split_root_callers::CursorMut::<'a, K, V, A>"
    for method in "$cursor::insert_after_unchecked" "$cursor::insert_before_unchecked" \
        "$base::VacantEntry::<'a, K, V, A>::insert_entry"; do
        printf '%s\n' "$method" "$method::{closure#0}"
    done
    printf '%s\n' "$base::OccupiedEntry::<'a, K, V, A>::into_mut" "$base::insert_twice" "$base::awaken_x" \
        own_first_slot finish_new_root_push cursor_sr_drop_lem entry_sr_drop_lem \
        "$base::OccupiedEntry_drop" "$base::OccupiedEntry_send" "$base::OccupiedEntry_own_mono"
    for number in 5 6 7; do
        printf '%s\n' "$base::__VeriFastClosure${number}__fn_once_"{pack,drop_check,call_check}
    done
}

check_caller_step_log() {
    local step_log=$1 allow_zero=${2:-0} label=${3:-caller}
    if grep -Ei 'inconsisten(t|cy).*axiom|axiom.*inconsisten(t|cy)|Detected an inconsistency' "$step_log" >&2; then
        return 1
    fi
    if [[ "$allow_zero" == 1 ]]; then
        if ! grep -Eq '^0 errors found \([0-9]+ statements verified\)' "$step_log"; then
            printf 'Caller target %s did not report 0 errors found\n' "$label" >&2
            return 1
        fi
    else
        if ! grep -Eq '^0 errors found \([1-9][0-9]* statements verified\)' "$step_log"; then
            printf 'Caller target %s did not verify a positive number of statements\n' "$label" >&2
            return 1
        fi
    fi
}

check_caller_log_coverage() {
    local log=$1
    expected_caller_items | sort > "$work_dir/caller-expected"
    sed -n "s/.*: Verifying function '\\(.*\\)'$/\\1/p" "$log" | sort -u > "$work_dir/caller-actual"
    diff -u "$work_dir/caller-expected" "$work_dir/caller-actual"
}

check_prod_diff() {
    check_caller_diff "$1"
    local dst=$1
    cp -a "$proof_dir/original" "$proof_dir/verified" "$dst/"
    diff -u "$dst/original/lib.rs" "$dst/verified/lib.rs"
    # The ghost module contains declarations only. Rust sees the whole block as a comment.
    { printf '/*@\n'; cat -- "$dst/verified/ghost.rsspec"; printf '@*/\n'; } >> "$dst/verified/node.rs"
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
    local inv=${1:-"$proof_dir/inventory.tsv"}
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
        {
            source = ($1 ~ /^<?btree::borrow::/ ? "borrow.rs" : ($1 ~ /^<?btree::mem::/ ? "mem.rs" : ($1 ~ /^<?btree::node::/ ? "node.rs" : "")))
            if (source != $2) { print "Line " NR ": body and source disagree" > "/dev/stderr"; exit 1 }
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
            if (total != 131 || count["borrow.rs"] != 4 || count["mem.rs"] != 4 || count["node.rs"] != 123) {
                print "Expected 131 bodies with 4 borrow, 4 mem and 123 node" > "/dev/stderr"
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
             "$sim/verifast-proofs/alloc/raw_vec/mod.rs" \
             "$sim/tmp-a" "$sim/tmp-b"

    cp "$library/alloc/src/collections/btree/"{node,borrow,mem}.rs "$sim/library/alloc/src/collections/btree/"
    cp "$library/contracts/safety/src/runtime.rs" "$sim/library/contracts/safety/src/"
    cp "$repo_root/verifast-proofs/patch-verifast-proofs.sh" "$sim/verifast-proofs/"
    cp -a "$proof_dir" "$sim/verifast-proofs/alloc/collections/btree/node.rs"
    if [[ -d "$repo_root/verifast-proofs/alloc/collections/btree/node.rs-negative" ]]; then
        cp -a "$repo_root/verifast-proofs/alloc/collections/btree/node.rs-negative" \
              "$sim/verifast-proofs/alloc/collections/btree/node.rs-negative"
    fi

    # Minimal fixtures for legacy proof directories (linked_list + raw_vec) so
    # patch-verifast-proofs.sh tests both legacy concurrent-edit safety and conflict rollback.
    printf 'line1\n' > "$sim/verifast-proofs/alloc/collections/linked_list.rs/README.md"
    printf 'v1\n' > "$sim/verifast-proofs/alloc/collections/linked_list.rs/original.txt"
    printf 'v1\n' > "$sim/verifast-proofs/alloc/collections/linked_list.rs/verified.txt"
    cat > "$sim/verifast-proofs/alloc/collections/linked_list.rs/update.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
if [[ ${SIM_LEGACY_CONCURRENT:-0} == 1 ]]; then
    printf 'updated\n' > verified.txt
    # Simulate user concurrently editing README.md in the REAL worktree while sandbox runs.
    printf 'user readme edit\n' >> "$SIM_ROOT/verifast-proofs/alloc/collections/linked_list.rs/README.md"
fi
EOF
    cat > "$sim/verifast-proofs/alloc/collections/linked_list.rs/verify.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
[[ ${SIM_LEGACY_FAIL_VERIFY:-0} == 0 ]]
EOF
    printf 'a\n' > "$sim/verifast-proofs/alloc/raw_vec/mod.rs/first.txt"
    printf 'b\n' > "$sim/verifast-proofs/alloc/raw_vec/mod.rs/second.txt"
    cat > "$sim/verifast-proofs/alloc/raw_vec/mod.rs/update.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
if [[ ${SIM_LEGACY_PARTIAL_CONFLICT:-0} == 1 ]]; then
    printf 'first updated\n' > first.txt
    printf '<<<<<<< conflict\n' > second.txt
    exit 1
fi
EOF
    printf '#!/usr/bin/env bash\nexit 0\n' > "$sim/verifast-proofs/alloc/raw_vec/mod.rs/verify.sh"
    printf '#!/usr/bin/env bash\nexit 0\n' > "$sim/verifast-proofs/alloc/collections/linked_list.rs-negative/update.sh"
    printf '#!/usr/bin/env bash\nexit 0\n' > "$sim/verifast-proofs/alloc/collections/linked_list.rs-negative/verify.sh"
    chmod +x \
        "$sim/verifast-proofs/alloc/collections/linked_list.rs/"{update,verify}.sh \
        "$sim/verifast-proofs/alloc/collections/linked_list.rs-negative/"{update,verify}.sh \
        "$sim/verifast-proofs/alloc/raw_vec/mod.rs/"{update,verify}.sh

    local proof=verifast-proofs/alloc/collections/btree/node.rs
    local negative=$proof-negative
    local patcher=verifast-proofs/patch-verifast-proofs.sh
    export SIM_ROOT="$sim"
    for dir in "$proof" "$negative"; do
        mv "$sim/$dir/update.sh" "$sim/$dir/update-real.sh"
        mv "$sim/$dir/verify.sh" "$sim/$dir/verify-real.sh"
        cat > "$sim/$dir/update.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
kind=${PWD##*/}
if [[ ${SIM_UPDATE_FAIL:-} == "$kind" ]]; then
    file=verified/node.rs
    if [[ $kind == node.rs-negative ]]; then file=verify-real.sh; fi
    printf '# partial update\n' >> "$file"
    touch "$SIM_ROOT/$kind.partial"
    exit 1
fi
bash update-real.sh
if [[ ${SIM_CONCURRENT_DURING_UPDATE:-0} == 1 && $kind == node.rs ]]; then
    # Simulate user editing original/node.rs in the real worktree while update.sh ran in sandbox (A-02).
    printf '\n// user concurrent edit during update\n' >> "$SIM_ROOT/verifast-proofs/alloc/collections/btree/node.rs/original/node.rs"
fi
touch "$SIM_ROOT/$kind.updated"
EOF
        cat > "$sim/$dir/verify.sh" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
kind=${PWD##*/}
# Forward metadata/patch checks invoked by update-real.sh so SIM_FAIL_NEG_VERIFY
# only triggers during the actual negative verification stage (A-04).
if [[ $kind == node.rs-negative && ( ${1:-} == --check-patches || ${1:-} == --check-manifest ) ]]; then
    exec bash verify-real.sh "$@"
fi
touch "$SIM_ROOT/$kind.verified"
if [[ $kind == node.rs ]]; then
    if [[ ${SIM_EDIT:-0} == 1 ]]; then
        printf '# neg concurrent edit\n' >> ../node.rs-negative/verify-real.sh
        printf '// concurrent edit\n' >> verified/node.rs
        exit 1
    fi
    if [[ ${SIM_EDIT_NEG_AFTER_POS_OK:-0} == 1 ]]; then
        # Simulate user editing the negative dir while positive verify succeeds (R2-01).
        printf '# user edit during pos verify\n' >> ../node.rs-negative/verify-real.sh
        exit 0
    fi
    if [[ ${SIM_CONTEND:-0} == 1 ]]; then
        # Contend from a DIFFERENT TMPDIR to verify lock is worktree-scoped (R2-02).
        if TMPDIR="$SIM_ROOT/tmp-b" SIM_CONTEND=0 bash "$SIM_ROOT/verifast-proofs/patch-verifast-proofs.sh" > "$SIM_ROOT/second.log" 2>&1; then
            exit 1
        fi
        grep -Fq 'Another patch-verifast-proofs.sh run is already active' "$SIM_ROOT/second.log"
    fi
    [[ ${SIM_FAIL_POS_VERIFY:-0} == 0 ]]
else
    [[ ${SIM_FAIL_NEG_VERIFY:-0} == 0 ]]
fi
EOF
    done

    (
        cd -- "$sim"
        git init -q
        git add .
        git update-ref refs/tags/baseline "$(git write-tree)"
        git symbolic-ref HEAD refs/tags/baseline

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
        git diff --quiet -- verifast-proofs/alloc/collections/btree

        # 5. Negative verification failure (A-04): negative update must pass real --check-patches,
        #    full negative verify must run and fail, and positive writes must roll back cleanly.
        rm -f node.rs-negative.updated node.rs-negative.verified
        if VERIFAST_HOME="$sim" SIM_FAIL_NEG_VERIFY=1 bash verifast-proofs/patch-verifast-proofs.sh >/dev/null 2>&1; then
            printf 'FAIL: patch-verifast-proofs.sh masked negative verify failure\n' >&2
            exit 1
        fi
        [[ -f node.rs-negative.updated && -f node.rs-negative.verified ]]
        git diff --quiet -- verifast-proofs/alloc/collections/btree

        # 6. Happy path of patch-verifast-proofs.sh succeeds and leaves synced tree.
        VERIFAST_HOME="$sim" bash verifast-proofs/patch-verifast-proofs.sh >/dev/null 2>&1
        diff -u library/alloc/src/collections/btree/node.rs \
                verifast-proofs/alloc/collections/btree/node.rs/original/node.rs
        git restore -- .

        # 7-8. A failing update must short-circuit that directory's verifier and leave worktree clean.
        for kind in node.rs node.rs-negative; do
            printf '\n// rollback after partial update\n' >> library/alloc/src/collections/btree/node.rs
            rm -f "$kind.verified" "$kind.partial"
            if SIM_UPDATE_FAIL=$kind VERIFAST_HOME="$sim" bash "$patcher" > "$sim/partial.log" 2>&1; then
                printf 'FAIL: ignored %s update failure\n' "$kind" >&2
                exit 1
            fi
            [[ -f "$kind.partial" && ! -e "$kind.verified" ]]
            git diff --exit-code -- "$proof" "$negative"
            git restore -- .
        done

        # 9. A-01 regression: real 3-way conflict on mem.rs after node.rs merges cleanly
        #    must leave zero modified files or conflict markers (both standalone and via patcher).
        printf '\n// benign upstream node edit\n' >> library/alloc/src/collections/btree/node.rs
        : > library/alloc/src/collections/btree/mem.rs
        if bash "$proof/update-real.sh" >/dev/null 2>&1; then
            printf 'FAIL: standalone update.sh ignored real 3-way conflict in mem.rs\n' >&2
            exit 1
        fi
        git diff --exit-code -- "$proof"
        if VERIFAST_HOME="$sim" bash "$patcher" >/dev/null 2>&1; then
            printf 'FAIL: patch-verifast-proofs.sh ignored real 3-way conflict in mem.rs\n' >&2
            exit 1
        fi
        git diff --exit-code -- "$proof" "$negative"
        git restore -- .

        # 10. A-02 regression: concurrent user edit to original/node.rs during update.sh
        #     must abort install and preserve the user edit untouched.
        printf '\n// upstream edit a-02\n' >> library/alloc/src/collections/btree/node.rs
        if SIM_CONCURRENT_DURING_UPDATE=1 VERIFAST_HOME="$sim" bash "$patcher" > "$sim/a02.log" 2>&1; then
            printf 'FAIL: overwrote concurrent user edit during update.sh\n' >&2
            exit 1
        fi
        grep -Fxq '// user concurrent edit during update' "$proof/original/node.rs"
        git diff --exit-code -- "$proof/verified"
        git restore -- .

        # 11-12. A-03 regressions: legacy updaters (linked_list concurrent README edit +
        #        raw_vec second-file merge conflict) preserve user edit and leave zero partial writes.
        if SIM_LEGACY_CONCURRENT=1 SIM_LEGACY_FAIL_VERIFY=1 VERIFAST_HOME="$sim" bash "$patcher" > "$sim/a03a.log" 2>&1; then
            printf 'FAIL: ignored legacy verify failure\n' >&2
            exit 1
        fi
        git diff --exit-code -- verifast-proofs/alloc/collections/linked_list.rs/verified.txt
        grep -Fxq 'user readme edit' verifast-proofs/alloc/collections/linked_list.rs/README.md
        git restore -- .
        if SIM_LEGACY_PARTIAL_CONFLICT=1 VERIFAST_HOME="$sim" bash "$patcher" > "$sim/a03b.log" 2>&1; then
            printf 'FAIL: ignored legacy partial conflict\n' >&2
            exit 1
        fi
        git diff --exit-code -- verifast-proofs/alloc/raw_vec/mod.rs
        git restore -- .

        # 13. Concurrent edits during failing positive verify: revert untouched original, preserve concurrent edits.
        printf '\n// upstream edit\n' >> library/alloc/src/collections/btree/node.rs
        if SIM_EDIT=1 VERIFAST_HOME="$sim" bash "$patcher" > "$sim/edit.log" 2>&1; then
            printf 'FAIL: ignored verification failure after concurrent edits\n' >&2
            exit 1
        fi
        git diff --exit-code -- "$proof/original"
        grep -Fxq '// upstream edit' "$proof/verified/node.rs"
        grep -Fxq '// concurrent edit' "$proof/verified/node.rs"
        grep -Fxq '# neg concurrent edit' "$negative/verify-real.sh"
        git restore -- .

        # 14. R2-01 regression: positive verify succeeds while user edits negative dir;
        #     negative update must NOT run/overwrite and rollback must preserve user edit.
        printf '\n// upstream edit r2-01\n' >> library/alloc/src/collections/btree/node.rs
        if SIM_EDIT_NEG_AFTER_POS_OK=1 VERIFAST_HOME="$sim" bash "$patcher" > "$sim/r201.log" 2>&1; then
            printf 'FAIL: accepted concurrent negative-dir edit after positive verify\n' >&2
            exit 1
        fi
        git diff --exit-code -- "$proof"
        grep -Fxq '# user edit during pos verify' "$negative/verify-real.sh"
        git restore -- .

        # 15. R2-02 regression: contending process with a DIFFERENT TMPDIR must still be blocked by flock.
        TMPDIR="$sim/tmp-a" SIM_CONTEND=1 VERIFAST_HOME="$sim" bash "$patcher" > "$sim/first.log" 2>&1
        grep -Fq 'Another patch-verifast-proofs.sh run is already active' "$sim/second.log"

        # 16-17. Embedded negative manifest & patch check via verify-real.sh.
        bash "$negative/verify-real.sh" --check-manifest > "$sim/neg-manifest.log"
        grep -Fq 'Negative manifest validated (17 cases: 16 verifast, 1 refinement)' "$sim/neg-manifest.log"
        bash "$negative/verify-real.sh" --check-patches > "$sim/neg-patches.log"
        grep -Fq 'Validated 17 negative mutation patches' "$sim/neg-patches.log"

        # 18. Caller full-name coverage must fail if outer method is missing even when its closure is present.
        expected_caller_items | while IFS= read -r item; do
            printf "0s: Verifying function '%s'\n" "$item"
        done > all.log
        check_caller_log_coverage all.log
        sed "/::insert_after_unchecked'$/d" all.log > missing.log
        grep -Fq "::insert_after_unchecked::{closure#0}'" missing.log
        if check_caller_log_coverage missing.log >/dev/null 2>&1; then
            printf 'FAIL: closure masked missing outer caller\n' >&2
            exit 1
        fi

        # 19-20. R2-05 regression: allow 0 statements ONLY for OccupiedEntry_send, reject 0 statements for insert_twice.
        printf '0 errors found (0 statements verified)\n' > zero.log
        printf '0 errors found (12 statements verified)\n' > nonzero.log
        check_caller_step_log zero.log 1 "OccupiedEntry_send"
        check_caller_step_log nonzero.log 0 "insert_twice"
        if check_caller_step_log zero.log 0 "insert_twice" 2>/dev/null; then
            printf 'FAIL: accepted 0 statements verified for insert_twice\n' >&2
            exit 1
        fi

        # 21-22. Reject inventory truncation and module mislabeling even with unchanged totals.
        sed '$d' "$proof/inventory.tsv" > truncated.tsv
        awk -F'\t' 'BEGIN {OFS=FS} NR==2 {$2="mem.rs"} NR==6 {$2="borrow.rs"} {print}' "$proof/inventory.tsv" > mislabeled.tsv
        for bad in truncated.tsv mislabeled.tsv; do
            if validate_inventory_file "$bad" > /dev/null 2>&1; then
                printf 'FAIL: accepted %s\n' "$bad" >&2
                exit 1
            fi
        done

        # 23-25. Compare all three caller method tails, including post-insert code.
        local src="$proof/callers/split_root_callers.rs"
        caller_tails "$src" > clean.tails
        for mutation in 's/Some(handle.left_edge())/None/' 's/Some(handle.right_edge())/None/' 's/length += 1 };/length += 2 };/' ; do
            sed "$mutation" "$src" > drift.rs
            caller_tails drift.rs > mutated.tails
            if cmp -s clean.tails mutated.tails; then
                printf 'FAIL: missed change to caller: %s\n' "$mutation" >&2
                exit 1
            fi
        done

        # 26. REV-02 regression: install-stage mktemp failure on the 2nd target must roll back
        #     the 1st installed file cleanly for both standalone update.sh and patch-verifast-proofs.sh.
        local real_mktemp fake_bin="$sim/fake-mktemp-bin"
        real_mktemp=$(command -v mktemp)
        mkdir -p "$fake_bin"
        cat > "$fake_bin/mktemp" <<EOF
#!/usr/bin/env bash
if [[ "\${1:-}" == *".vf-tmp."* || "\${1:-}" == *".vf-install."* ]]; then
    count=0
    if [[ -f "\$FAKE_MKTEMP_COUNT" ]]; then count=\$(cat "\$FAKE_MKTEMP_COUNT"); fi
    count=\$((count + 1))
    printf '%s\n' "\$count" > "\$FAKE_MKTEMP_COUNT"
    if [[ "\$count" -eq 2 ]]; then
        exit 73
    fi
fi
exec "$real_mktemp" "\$@"
EOF
        chmod +x "$fake_bin/mktemp"
        printf '\n// rev-02 upstream edit\n' >> library/alloc/src/collections/btree/node.rs
        rm -f "$sim/mktemp.cnt"
        if PATH="$fake_bin:$PATH" FAKE_MKTEMP_COUNT="$sim/mktemp.cnt" bash "$proof/update-real.sh" >/dev/null 2>&1; then
            printf 'FAIL: standalone update.sh ignored install-stage mktemp failure\n' >&2
            exit 1
        fi
        git diff --exit-code -- "$proof"
        [[ -z "$(find "$proof" -name '*.vf-*' -print)" ]]
        rm -f "$sim/mktemp.cnt"
        if PATH="$fake_bin:$PATH" FAKE_MKTEMP_COUNT="$sim/mktemp.cnt" VERIFAST_HOME="$sim" bash "$patcher" >/dev/null 2>&1; then
            printf 'FAIL: patch-verifast-proofs.sh ignored install-stage mktemp failure\n' >&2
            exit 1
        fi
        git diff --exit-code -- "$proof" "$negative"
        [[ -z "$(find "$proof" -name '*.vf-*' -print)" ]]
        git restore -- .

        # 27. REV-05 regression: upstream file changing during merge-file in standalone update.sh
        #     must abort without installing mismatched original/verified snapshots.
        local real_git fake_git_bin="$sim/fake-git-bin"
        real_git=$(command -v git)
        mkdir -p "$fake_git_bin"
        cat > "$fake_git_bin/git" <<EOF
#!/usr/bin/env bash
"$real_git" "\$@"
rc=\$?
if [[ "\${1:-}" == "merge-file" && "\$rc" -eq 0 && ! -f "$sim/rev05.fired" ]]; then
    touch "$sim/rev05.fired"
    printf '\n// rev-05 mid-run upstream mutation\n' >> "$sim/library/alloc/src/collections/btree/node.rs"
fi
exit "\$rc"
EOF
        chmod +x "$fake_git_bin/git"
        printf '\n// rev-05 initial upstream edit\n' >> library/alloc/src/collections/btree/node.rs
        rm -f "$sim/rev05.fired"
        if PATH="$fake_git_bin:$PATH" bash "$proof/update-real.sh" >/dev/null 2>&1; then
            printf 'FAIL: standalone update.sh installed mismatched snapshots after upstream change\n' >&2
            exit 1
        fi
        [[ -f "$sim/rev05.fired" ]]
        git diff --exit-code -- "$proof"
        git restore -- .
    )
    printf 'Updater tests PASSED (27/27 checks)\n'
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
        printf 'Production diff, caller fidelity, ghost-strip byte identity, safety runtime passthrough, and inventory checks PASSED\n'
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

cat > safety.rs <<'EOF'
use proc_macro::TokenStream;
extern crate proc_macro;
#[proc_macro_attribute]
pub fn requires(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute]
pub fn ensures(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute]
pub fn loop_invariant(_: TokenStream, item: TokenStream) -> TokenStream { item }
EOF
rustc +nightly-2026-09-25 --edition=2024 --crate-name safety --crate-type proc-macro \
    safety.rs -o libsafety.so

# Install the project specs in a disposable copy of the pinned stock tree.
mkdir specs
cp -a "$tool/rust/." specs/
cp "$proof_dir/specs/std_extra.rsspec" specs/
patch --batch --forward --fuzz=0 -s -d specs -p1 < "$proof_dir/specs/std_overlay.patch"

report_coverage() {
    local vf_log=$1 refinement_log=$2 refinement_ok=$3
    sed -n "s/.*: Verifying function '\(.*\)'$/\1/p" "$vf_log" |
        sed -E "s/^btree::(borrow|mem|node)::</</; s/'[a-zA-Z0-9_]+/'_/g" | sort -u > proved.txt
    tail -n +2 "$proof_dir/inventory.tsv" | cut -f1 | sort -u > inventory-bodies.txt

    if "$refinement_ok"; then
        sed -n 's/^Checking function body //p' "$refinement_log" | sort -u > exported.txt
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
}

verify_callers() {
    local debug=$1
    local caller_dir="$work_dir/callers-$debug"
    mkdir -p "$caller_dir"
    cp -a "$work_dir/verified" "$caller_dir/verified"
    cp "$proof_dir/callers/split_root_callers.rs" "$caller_dir/verified/split_root_callers.rs"
    sed -i '$s/^}$/    mod split_root_callers;\n}/' "$caller_dir/verified/lib.rs"

    local -a closure_starts helpers
    local src="$caller_dir/verified/split_root_callers.rs"
    mapfile -t helpers < <(grep -nE "^lem |fn (into_mut|insert_twice|awaken_x)\b" "$src" | cut -d: -f1)
    mapfile -t closure_starts < <(grep -nF "|ins|" "$src" | cut -d: -f1)
    if [[ ${#closure_starts[@]} -ne 3 ]]; then
        printf 'Expected 3 fn_once_contract caller closures, found %d\n' "${#closure_starts[@]}" >&2
        return 1
    fi

    local rust_args="--edition=2024 -C panic=unwind -C debug-assertions=$debug --crate-name ch4_btree --extern safety=$work_dir/libsafety.so"
    rust_args+=' --vf-rust-mir-exporter:preserve-overflow-checks --vf-rust-mir-exporter:closure-specs'

    local caller_log="$caller_dir/callers-all.log"
    : > "$caller_log"
    local ln step_log line_text allow_zero
    for ln in "${helpers[@]}" "${closure_starts[@]}"; do
        step_log="$caller_dir/caller-$ln.log"
        line_text=$(sed -n "${ln}p" "$src")
        allow_zero=0
        # OccupiedEntry_send is explicitly documented as vacuous (is_Send == false).
        if [[ "$line_text" == *"OccupiedEntry_send"* ]]; then
            allow_zero=1
        fi
        # Scoped -allow_dead_code is required ONLY for -focus slices (never used on main 131/131 run).
        if ! (cd -- "$caller_dir" && "$tool/verifast" -target Linux64 -verbose 1 -allow_dead_code \
                -rust_local_drop -rust_restricted_contracts \
                -focus "verified/./split_root_callers.rs:$ln" \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$rust_args" \
                verified/lib.rs > "$step_log" 2>&1); then
            grep -n -C 3 -E 'error:|warning:' "$step_log" | tail -n 40 >&2 || tail -n 35 "$step_log" >&2
            return 1
        fi
        if ! check_caller_step_log "$step_log" "$allow_zero" "line $ln"; then
            return 1
        fi
        cat "$step_log" >> "$caller_log"
    done

    check_caller_log_coverage "$caller_log" || return 1
    printf "Caller proofs (debug=%s): %d items (6 functions, 3 closures, 7 lemmas, 6 checked obligations, 3 trusted packs)\n" \
        "$debug" "$(wc -l < "$work_dir/caller-actual")"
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
        grep -E '^0 errors found \([1-9][0-9]* statements verified\)' "$vf_log"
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
