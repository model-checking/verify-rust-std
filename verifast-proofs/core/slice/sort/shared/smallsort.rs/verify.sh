#!/usr/bin/env bash
set -eo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export VFVERSION=26.10
. ../../../../../setup-verifast-home
set +x
set -u

tmpdir=$(mktemp -d)
trap 'rm -rf -- "$tmpdir"' EXIT
trap 'exit 124' TERM
trap 'exit 130' INT

upstream=../../../../../../library/core/src/slice/sort/shared/smallsort.rs
if ! diff -u "$upstream" original/smallsort.rs; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
fi

cp -R native-directives "$tmpdir/expected"
awk '
    /^unsafe fn insert_tail[<(]/ { in_insert_tail = 1; definitions++ }
    in_insert_tail && $0 == "}" {
        if (previous == "    }" && previous2 == "        }" && previous3 == "            }" &&
            previous4 == "                break;" && previous5 == "            if !is_less(&tmp, &*sift) {") {
            print "        ptr::copy_nonoverlapping(gap_guard.src, gap_guard.dst, gap_guard.len);"
            print "        mem::forget(gap_guard);"
            exits++
        }
        in_insert_tail = 0
    }
    NR > 1 { print previous }
    { previous5 = previous4; previous4 = previous3; previous3 = previous2; previous2 = previous; previous = $0 }
    END {
        if (NR > 0) print previous
        if (definitions != 1 || exits != 1) {
            print "Expected one normal-return exit with a live gap guard in insert_tail" > "/dev/stderr"
            exit 1
        }
    }
' native-directives/smallsort.rs > "$tmpdir/expected/smallsort.rs"
diff -ru "$tmpdir/expected" with-directives
awk '
    /^@@ / { hunks++ }
    END {
        if (hunks != 1) {
            print "Expected one hunk in with-directives.patch" > "/dev/stderr"
            exit 1
        }
    }
' with-directives.patch
cp -R native-directives "$tmpdir/patched"
patch --batch --forward --fuzz=0 --no-backup-if-mismatch -d "$tmpdir/patched" -p1 < with-directives.patch
diff -ru "$tmpdir/expected" "$tmpdir/patched"

freeze_contract() {
    awk -v implementation="$2" '
        BEGIN {
            prefix = implementation == "default" ? "default[[:space:]]+" : ""
            declaration = "^[[:space:]]*" prefix "fn[[:space:]]+small_sort[<(]"
        }
        /^impl<.*>[[:space:]]+UnstableSmallSortFreezeTypeImpl[[:space:]]+for[[:space:]]+T[[:space:]]*\{/ {
            in_freeze_impl = 1
        }
        /^}/ { in_freeze_impl = 0 }
        (implementation == "forwarder" && /^[[:space:]]*fn unstable_freeze_small_sort__VeriFast_wrapper[<(]/) ||
            (in_freeze_impl && $0 ~ declaration) {
            in_contract = 1
            declarations++
            next
        }
        /^[[:space:]]*(\{|\}|safety_proof[[:space:]]*\{|\/\/@ on_unwind_ens)/ { in_contract = 0 }
        in_contract {
            if (/\/\*@/) ghost = 1
            if (ghost || /\/\/@/) {
                line = $0
                gsub(/\/\*@|@\*\/|\/\/@/, "", line)
                sub(/^[[:space:]]+/, "", line)
                if (line ~ /^(req|ens)[[:space:]]/) {
                    if (clause != "") failed = 1
                    clause = substr(line, 1, 3)
                    contract = ""
                }
                if (clause != "") {
                    contract = contract " " line
                    if (line ~ /;[[:space:]]*$/) {
                        gsub(/sort_theory::/, "", contract)
                        gsub(/[[:space:]]+/, " ", contract)
                        sub(/^ /, "", contract)
                        sub(/ $/, "", contract)
                        print contract
                        clauses[clause]++
                        clause = ""
                    }
                }
            }
            if (/@\*\//) ghost = 0
        }
        END {
            if (failed || declarations != 1 || clauses["req"] != 1 || clauses["ens"] != 1 || clause != "") {
                print FILENAME ": expected one req and one ens for " implementation > "/dev/stderr"
                exit 1
            }
        }
    ' "$1"
}

freeze_contract std_extra.rsspec forwarder > "$tmpdir/forwarder.contract"
freeze_contract verified/default_impls/smallsort.rs default > "$tmpdir/default.contract"
freeze_contract verified/specialized_impls/smallsort.rs specialized > "$tmpdir/specialized.contract"
diff -u "$tmpdir/forwarder.contract" "$tmpdir/default.contract"
diff -u "$tmpdir/forwarder.contract" "$tmpdir/specialized.contract"

if grep -rEn 'allow[_]assume|ignore[_]ref_creation|assume[_]correct|assume[[:space:]]*\([[:space:]]*false[[:space:]]*\)|\bp[y]thon(3)?\b' . ../smallsort.rs-negative; then
    printf 'Found a prohibited proof directive or dependency\n' >&2
    exit 1
fi
if find . ../smallsort.rs-negative -type f -name '*.py' | grep -q .; then
    printf 'Found a prohibited script file\n' >&2
    exit 1
fi
find . ../smallsort.rs-negative -type f \( -name '*.rs' -o -name '*.rsspec' \) -exec awk '
    FNR == 1 { ghost = 0 }
    /\/\*@/ { ghost = 1 }
    (ghost || /\/\/@/) && /(^|[^[:alnum:]_:])assume[[:space:]]*\(/ {
        print FILENAME ":" FNR ": unexpected ghost assumption" > "/dev/stderr"
        failed = 1
    }
    /@\*\// { ghost = 0 }
    END { exit failed }
' {} +

check_refinement() (
    ulimit -v 6291456 || exit 1
    timeout 120s "$VERIFAST_HOME/bin/refinement-checker" --rustc-args "--edition 2024" "$@"
)

refinement_failed=0
check_refinement --ignore-directives original/lib.rs native-directives/lib.rs || refinement_failed=1
for unit in default_impls specialized_impls; do
    check_refinement with-directives/lib.rs "verified/$unit/lib.rs" || refinement_failed=1
done
if (( refinement_failed )); then
    exit 1
fi

for unit in default_impls specialized_impls; do
    log="$tmpdir/$unit.log"
    rustc_args="--edition 2024 --cfg verifast_smallsort_witnesses"
    if [[ $unit == specialized_impls ]]; then
        rustc_args+=" --cfg verifast_smallsort_specialized_impls"
    fi
    if ! (
        ulimit -v 6291456 || exit 1
        timeout 120s "$VERIFAST_HOME/bin/verifast" -rustc_args "$rustc_args" \
            -skip_specless_fns -ignore_unwind_paths -extern_spec '=std_extra.rsspec' \
            -verbose 1 "verified/$unit/lib.rs"
    ) > "$log" 2>&1; then
        tail -n 100 "$log" >&2
        exit 1
    fi
    result=$(grep -E '^0 errors found\b' "$log")
    printf '%s %s\n' "$unit" "$result"
done

awk -F "Verifying function '" \
    -v defaults=verified/default_impls/smallsort.rs \
    -v specialized=verified/specialized_impls/smallsort.rs '
    function read_source(path, unit,   line, nr, status, network, width) {
        while ((status = (getline line < path)) > 0) {
            source[unit, ++nr] = line
            if (line ~ /^fn sort(9|13)_optimal[<(]/) {
                network = line ~ /^fn sort9_optimal/ ? 9 : 13
                safe_declarations[unit, network]++
            } else if (line == "{") {
                network = 0
            } else if (network && line ~ /^safety_proof[[:space:]]*\{/) {
                safety_proofs[unit, network]++
            }
        }
        close(path)
        if (status < 0) fail("Cannot read " path)
        for (width = 9; width <= 13; width += 4) {
            if (safe_declarations[unit, width] != 1 || safety_proofs[unit, width] != 1) {
                fail(path ": expected a safe sort" width "_optimal declaration with a safety_proof")
            }
        }
    }
    function fail(message) {
        print message > "/dev/stderr"
        failed = 1
    }
    BEGIN {
        read_source(defaults, "default_impls")
        read_source(specialized, "specialized_impls")
        k = split("StableSmallSortTypeImpl UnstableSmallSortTypeImpl UnstableSmallSortFreezeTypeImpl", traits, " ")
        for (j = 1; j <= k; j++) {
            trait_for["smallsort::<T as smallsort::" traits[j] ">::small_sort"] = traits[j]
        }
        targets = "small_sort_fallback small_sort_general small_sort_general_with_scratch small_sort_network"
        targets = targets " swap_if_less sort9_optimal sort13_optimal insert_tail insertion_sort_shift_left sort4_stable sort8_stable"
        targets = targets " merge_up merge_down bidirectional_merge has_efficient_in_place_swap"
        targets = targets " prepare_cell_comparison swap_selected_values__VeriFast_wrapper"
        targets = targets " open_sort_scratch close_scratch_half ord4_reversed_middle"
        targets = targets " fill_single_gap__VeriFast_wrapper copy_array_cell__VeriFast_wrapper"
        targets = targets " merge_up_from_array__VeriFast_wrapper merge_down_from_array__VeriFast_wrapper merge_middle__VeriFast_wrapper"
        targets = targets " extend_presorted__VeriFast_wrapper finish_small_sort_general__VeriFast_wrapper"
        n = split(targets, expected, " ")
        w = split("functional_mode_witness safety_mode_witness sort_tagged_four swap_cells_with_mutating_comparator sort_cells_with_mutating_comparator sort_non_copy_zst_pair", witnesses, " ")
    }
    NF == 2 && $2 ~ /^(smallsort|comparator_witnesses)::/ {
        name = $2
        sub(/\047[[:space:]]*$/, "", name)
        if (name ~ /::small_sort$/) {
            unit = FILENAME == ARGV[1] ? "default_impls" : "specialized_impls"
            loc = $1
            sub(/^.*smallsort\.rs\(/, "", loc)
            sub(/,.*$/, "", loc)
            if (!(name in trait_for) || index($1, "verified/" unit "/smallsort.rs(") == 0 ||
                loc !~ /^[0-9]+$/) {
                fail("Unexpected small_sort entry in " unit " for " name)
                next
            }
            declaration = unit == "default_impls" ? "default[[:space:]]+fn" : "fn"
            if (source[unit, loc] !~ ("^[[:space:]]*" declaration "[[:space:]]+small_sort[<(]")) {
                fail("Wrong small_sort declaration at " unit "/smallsort.rs line " loc " for " name)
                next
            }
            key = FILENAME SUBSEP trait_for[name]
            if (key in implementations && implementations[key] != loc) {
                fail("Multiple small_sort declarations in " unit " for " trait_for[name])
            }
            implementations[key] = loc
        }
        if (name ~ /CopyOnDrop.*::drop$/) drop[FILENAME] = 1
        if (name ~ /^comparator_witnesses::<comparator_witnesses::PureTaggedLt as std::ops::FnMut<.*>::call_mut$/) {
            call_mut[FILENAME] = 1
        }
        module = name
        sub(/::.*/, "", module)
        sub(/^.*::/, "", name)
        functions[FILENAME SUBSEP module SUBSEP name] = 1
    }
    END {
        for (i = 1; i < ARGC; i++) {
            for (j = 1; j <= k; j++) {
                if (!((ARGV[i] SUBSEP traits[j]) in implementations)) {
                    fail("Missing small_sort proof for " traits[j] " in " ARGV[i])
                }
            }
            if (!drop[ARGV[i]]) {
                fail("Missing proof for CopyOnDrop::drop in " ARGV[i])
            }
            if (!call_mut[ARGV[i]]) {
                fail("Missing proof for PureTaggedLt::call_mut in " ARGV[i])
            }
            for (j = 1; j <= n; j++) {
                if (!functions[ARGV[i] SUBSEP "smallsort" SUBSEP expected[j]]) {
                    fail("Missing proof for " expected[j] " in " ARGV[i])
                }
            }
            for (j = 1; j <= w; j++) {
                key = ARGV[i] SUBSEP "comparator_witnesses" SUBSEP witnesses[j]
                if (!functions[key]) {
                    fail("Missing proof for " witnesses[j] " in " ARGV[i])
                }
            }
        }
        if (!failed) print "Verified the 3 default and 3 specialized small_sort declarations and all required helpers and witnesses"
        exit failed
    }
' "$tmpdir/default_impls.log" "$tmpdir/specialized_impls.log"
