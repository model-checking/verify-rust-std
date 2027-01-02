set -e

export VFVERSION=26.10

# Negative tests of the proof in ../flt2dec: every patch in mutants/ breaks the proof or the code, and has to be refused.
# Each patch says in its header what it breaks, which tool has to refuse it, and, for VeriFast, in which function.
#
# Like ../flt2dec/verify.sh, this needs the changed VeriFast that ../flt2dec/README.md names, so it is not called from
# check-verifast-proofs-negative.sh: with release 26.10 every mutant would fail for the wrong reason. Put the `bin` directory
# of that VeriFast on the PATH.
#
#   bash verify.sh [NAME-PATTERN]
#
# checks the mutants whose names match the shell pattern (default: all), except those that match SKIP if it is set.
# The workflow runs the mutants of dragon's format_exact, which takes most of VeriFast's time, in a job of their own.
#
# The proof is for aarch64 without NEON. On another host, run with VFTARGET=aarch64-unknown-linux-gnu.
#
# VeriFast takes about half an hour on the whole crate, so each VeriFast mutant is checked with
# -focus on the function it changes: every mutation replaces one line by one line, so the line in the patch's Focus field
# is the first line of that function both with and without the mutant. That function is first verified WITHOUT the
# mutant, with the same options and the same -focus, so a refusal of the mutant counts only where the proof itself passes.

cd "$(dirname "$0")"
PROOF=../flt2dec
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# The options of the first run of ../flt2dec/verify.sh, with debug assertions off.
TRUST=()
while IFS= read -r FN; do [ -n "$FN" ] && TRUST+=(-trust_fn "$FN"); done < "$PROOF/trusted_fns.txt"
ARGS="--edition 2024 -C target-feature=-neon -C overflow-checks=off${VFTARGET:+ --target $VFTARGET}"
RUSTC_ARGS="$ARGS -C debug-assertions=off"
vf() { # DIR FOCUS OUT [RUN]
  # RUN `panic` (the patch's Run field): the second run of ../flt2dec/verify.sh, with the paths after a panic checked (no
  # -ignore_unwind_paths). Otherwise the first run.
  local UNWIND=-ignore_unwind_paths
  [ "${4:-}" = panic ] && UNWIND=
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns $UNWIND -wrapping_arithmetic \
    -track_raw_ref_mut -allow_dead_code "${TRUST[@]}" -focus "$1/$2" "$1/lib.rs" > "$3" 2>&1
}
rc() { # DIR OUT: step 2 of the refinement check of ../flt2dec/verify.sh
  refinement-checker --rustc-args "$RUSTC_ARGS" "$PROOF/original-directives/lib.rs" "$1/lib.rs" > "$2" 2>&1
}

field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

PATTERN=${1:-*}
selected() {
  for M in mutants/$PATTERN.patch; do
    [ -e "$M" ] || continue
    if [ -n "${SKIP:-}" ]; then case "$(basename "$M" .patch)" in $SKIP) continue ;; esac; fi
    echo "$M"
  done
}
MUTANTS=$(selected)
[ -n "$MUTANTS" ] || stop "No mutant matches $PATTERN${SKIP:+ without $SKIP}."

# A mutant only counts if the proof without it passes with the same tools and options.
rc "$PROOF/verified" "$TMP/out" && grep -q '^No refinement errors found' "$TMP/out" \
  || { tail -n 20 "$TMP/out"; stop "The proof itself does not refine original-directives/."; }
echo "ok: the proof without mutants refines original-directives/"
CLEAN=" "
for M in $MUTANTS; do
  [ "$(field Refused-by "$M")" = verifast ] || continue
  FOCUS=$(field Focus "$M"); FN=$(field Function "$M"); RUN=$(field Run "$M")
  case "$CLEAN" in *" $FOCUS@$RUN "*) continue ;; esac
  vf "$PROOF/verified" "$FOCUS" "$TMP/out" "$RUN" || { tail -n 20 "$TMP/out"; stop "The proof itself is refused, -focus $FOCUS ${RUN:+(run $RUN)}."; }
  grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors, -focus $FOCUS ${RUN:+(run $RUN)}."
  grep -qF "Verifying function '$FN'" "$TMP/out" || stop "-focus $FOCUS does not verify $FN."
  echo "ok: without mutants, $FN passes (-focus $FOCUS${RUN:+, run $RUN})"
  CLEAN="$CLEAN$FOCUS@$RUN "
done

N=0
FAILED=0
for M in $MUTANTS; do
  NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FN=$(field Function "$M"); FOCUS=$(field Focus "$M"); RUN=$(field Run "$M")
  case "$RUN" in ""|panic) ;; *) stop "$NAME: Run is neither empty nor panic." ;; esac
  [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
  rm -rf "$TMP/m"
  cp -R "$PROOF/verified" "$TMP/m"
  patch -s -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../flt2dec/verified."
  N=$((N + 1))
  case "$BY" in
    verifast)
      [ -n "$FN" ] && [ -n "$FOCUS" ] || stop "$NAME: no function or no focus named."
      if vf "$TMP/m" "$FOCUS" "$TMP/out" "$RUN"; then
        echo "FAIL $NAME: VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
      fi
      ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //' | cut -c 1-100)
      # The error has to come while VeriFast verifies the function that the mutant changes, not from parsing or type checking.
      # Checking a function's safety proof ("Function '...': Function prototype implementation check") counts as verifying it.
      LAST=$(awk '/: error: / { exit } /Verifying function |: Function prototype implementation check/ { l = $0 } END { print l }' "$TMP/out")
      if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "'$FN'"; then
        echo "FAIL $NAME: refused for another reason: ${ERR:-no error line}; last function: ${LAST:-none}"; tail -n 5 "$TMP/out"
        FAILED=$((FAILED + 1)); continue
      fi
      echo "ok   $NAME -- $ERR" ;;
    refinement-checker)
      if rc "$TMP/m" "$TMP/out" || grep -q '^No refinement errors found' "$TMP/out"; then
        echo "FAIL $NAME: the refinement checker accepts it"; FAILED=$((FAILED + 1)); continue
      fi
      echo "ok   $NAME -- refinement checker: $(grep -m 1 -i 'error' "$TMP/out" | cut -c 1-100)" ;;
    *) stop "$NAME: Refused-by is neither verifast nor refinement-checker." ;;
  esac
done
echo "$((N - FAILED)) of $N mutants refused"
[ "$FAILED" = 0 ] || stop "$FAILED mutants were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
