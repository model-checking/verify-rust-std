set -e

export VFVERSION=26.10

# Negative tests of the proof in ../atomic.rs: every patch in mutants/ breaks the proof or the code, and has to be refused.
# Each patch says in its header what it breaks, which tool has to refuse it, and, for VeriFast, in which function.
#
# Like ../atomic.rs/verify.sh, this needs the changed VeriFast that ../atomic.rs/README.md names, so it is not called from
# check-verifast-proofs-negative.sh: with release 26.10 every mutant would fail for the wrong reason. It is run by
# .github/workflows/verifast-challenge-7.yml. Put the `bin` directory of that VeriFast on the PATH.
#
#   bash verify.sh [NAME-PREFIX]
#
# The from_ptr proofs of AtomicI128/AtomicU128 need a target with 128-bit atomics: on an x86_64 host, run with
# VFTARGET=aarch64-unknown-linux-gnu.

cd "$(dirname "$0")"
PROOF=../atomic.rs
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

# The options of ../atomic.rs/verify.sh (paths after a panic included), with debug assertions on and off.
vf() { # DIR OUT
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume "$1/lib.rs" > "$2" 2>&1
}
rc() { # DIR OUT
  refinement-checker --rustc-args "$RUSTC_ARGS" "$PROOF/original/lib.rs" "$1/lib.rs" > "$2" 2>&1
}

N=0
FAILED=0
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2021 -C panic=unwind -C debug-assertions=$DEBUG${VFTARGET:+ --target $VFTARGET}"

  # A mutant only counts if the proof without it passes with the same tools and options.
  vf "$PROOF/verified" "$TMP/out" || { tail -n 20 "$TMP/out"; stop "The proof itself is refused (debug assertions $DEBUG)."; }
  grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors (debug assertions $DEBUG)."
  rc "$PROOF/verified" "$TMP/out" && grep -q '^No refinement errors found' "$TMP/out" \
    || { tail -n 20 "$TMP/out"; stop "The proof itself does not refine original/ (debug assertions $DEBUG)."; }
  echo "ok: the proof without mutants passes (debug assertions $DEBUG)"

  for M in mutants/${1:-}*.patch; do
    [ -e "$M" ] || stop "No mutant matches ${1:-}."
    NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FN=$(field Function "$M")
    [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
    rm -rf "$TMP/m"
    cp -R "$PROOF/verified" "$TMP/m"
    patch -s -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../atomic.rs/verified."
    N=$((N + 1))
    case "$BY" in
      verifast)
        [ -n "$FN" ] || stop "$NAME: no function named."
        if vf "$TMP/m" "$TMP/out"; then
          echo "FAIL $NAME ($DEBUG): VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
        fi
        ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //' | cut -c 1-100)
        # The error has to come while VeriFast verifies the function that the mutant changes, not from parsing or type checking.
        LAST=$(awk '/: error: / { exit } /Verifying function / { l = $0 } END { print l }' "$TMP/out")
        if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "'$FN'"; then
          echo "FAIL $NAME ($DEBUG): refused for another reason: ${ERR:-no error line}; last function: ${LAST:-none}"; tail -n 5 "$TMP/out"
          FAILED=$((FAILED + 1)); continue
        fi
        echo "ok   $NAME ($DEBUG) -- $ERR" ;;
      refinement-checker)
        if rc "$TMP/m" "$TMP/out" || grep -q '^No refinement errors found' "$TMP/out"; then
          echo "FAIL $NAME ($DEBUG): the refinement checker accepts it"; FAILED=$((FAILED + 1)); continue
        fi
        echo "ok   $NAME ($DEBUG) -- refinement checker: $(grep -m 1 -i 'error' "$TMP/out" | cut -c 1-100)" ;;
      *) stop "$NAME: Refused-by is neither verifast nor refinement-checker." ;;
    esac
  done
done
echo "$((N - FAILED)) of $N cases refused (each mutant with debug assertions on and off)"
[ "$FAILED" = 0 ] || stop "$FAILED cases were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
