set -e

# Negative tests of the proof in ../adapters.rs: every patch in mutants/ breaks the proof or the code, and has to be refused.
# Each patch says in its header what it breaks, in which function VeriFast has to refuse it, and in which run of
# ../adapters.rs/verify.sh (1: cloned, copied, fuse, map; 2: Skip; 3: Enumerate), with that run's options.
#
# Like ../adapters.rs/verify.sh, this needs the VeriFast that ../adapters.rs/README.md names, so it is not yet called from
# check-verifast-proofs-negative.sh. Put its `bin` directory on the PATH.
#
#   bash verify.sh [NAME-PREFIX]
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
PROOF=../adapters.rs
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

if rustup which --toolchain "$TOOLCHAIN" rustc > /dev/null 2>&1 && [ "$(command -v rustc)" != "$(rustup which --toolchain "$TOOLCHAIN" rustc)" ]; then RUSTC="rustc +$TOOLCHAIN"; else RUSTC=rustc; fi
$RUSTC --crate-type proc-macro --out-dir "$TMP" "$PROOF/safety-stub/safety.rs"
SAFETY=$(ls "$TMP"/libsafety.*)

ON="--edition 2024 -C panic=unwind -C debug-assertions=on -C overflow-checks=on --extern safety=$SAFETY"
OFF="--edition 2024 -C panic=unwind -C debug-assertions=off -C overflow-checks=off --extern safety=$SAFETY"
# Runs VeriFast on the crate in directory $2, as ../adapters.rs/verify.sh does. Since the VeriFast of
# ch16-fixes-2026-12-23 that script has one run, with overflow checks on and with them off. Runs 1, 2 and 3 are that run
# with them on (1: zip, Map, StepBy; 2: Skip; 3: Enumerate). Run 4 is that run with them off: then Enumerate's
# `count + idx` wraps instead of panicking, so a mutant of Enumerate is tried in both 3 and 4. A mutant of
# StepBy::original_step is tried in both 1 and 4: `unchecked_add` is checked for overflow in both builds.
run() {
  case "$1" in
    1|2|3) verifast -verbose 1 -skip_specless_fns -allow_dead_code -rustc_args "$ON" "$2/lib.rs" ;;
    4) verifast -verbose 1 -skip_specless_fns -allow_dead_code -rustc_args "$OFF" "$2/lib.rs" ;;
    *) return 2 ;;
  esac
}

# A mutant only counts if the proof without it passes with the same tools and options.
for R in 1 4; do
  run $R "$PROOF/verified" > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself is refused in run $R."; }
  grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors in run $R."
done
echo "ok: the proof without mutants passes with overflow checks on and off"

field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

N=0
FAILED=0
for M in mutants/${1:-}*.patch; do
  [ -e "$M" ] || stop "No mutant matches ${1:-}."
  NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FN=$(field Function "$M"); RUNS=$(field Run "$M")
  [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
  [ "$BY" = verifast ] || stop "$NAME: Refused-by is not verifast."
  [ -n "$FN" ] || stop "$NAME: no function named."
  [ -n "$RUNS" ] || stop "$NAME: no run named."
  rm -rf "$TMP/m"
  cp -R "$PROOF/verified" "$TMP/m"
  patch -s -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../adapters.rs/verified."
  for R in $RUNS; do
    N=$((N + 1))
    if run "$R" "$TMP/m" > "$TMP/out" 2>&1; then
      echo "FAIL $NAME (run $R): VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
    fi
    ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //' | cut -c 1-100)
    # The error has to come while VeriFast verifies the function that the mutant changes, not from parsing or type checking.
    LAST=$(awk '/: error: / { exit } /Verifying function / { l = $0 } END { print l }' "$TMP/out")
    if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "$FN'"; then
      echo "FAIL $NAME (run $R): refused for another reason: ${ERR:-no error line}; last function: ${LAST:-none}"; tail -n 5 "$TMP/out"
      FAILED=$((FAILED + 1)); continue
    fi
    echo "ok   $NAME (run $R) -- $ERR"
  done
done
echo "$((N - FAILED)) of $N mutants refused"
[ "$FAILED" = 0 ] || stop "$FAILED mutants were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
