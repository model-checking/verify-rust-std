set -e

export VFVERSION=26.10

# Negative tests of the proof in ../smallsort.rs: every patch in mutants/ breaks the proof or the code, and has to be refused. Each
# patch says in its header what it breaks, which function VeriFast checks (Focus), with the options of which run of
# ../smallsort.rs/verify.sh (Run), which tool has to refuse it, and, for VeriFast, the start of the expected message.
#
# Like ../smallsort.rs/verify.sh, this needs the changed VeriFast that ../smallsort.rs/README.md names, so it is not called from
# check-verifast-proofs-negative.sh: with release 26.10 every mutant would fail for the wrong reason. It is run by
# .github/workflows/verifast-challenge-8.yml. Put the `bin` directory of that VeriFast on the PATH.
#
#   bash verify.sh [NAME-PREFIX]
#
# On a host other than aarch64, run with VFTARGET=aarch64-unknown-linux-gnu.

cd "$(dirname "$0")"
PROOF=$(cd ../smallsort.rs && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
field() { sed -n "s/^$1: //p" "$2" | head -n 1; }
RUSTC_ARGS="--edition 2021${VFTARGET:+ --target $VFTARGET}"

# The options of the two runs of ../smallsort.rs/verify.sh, on one function at a time (-focus):
# first: without the paths after a panic and with wrapping arithmetic; panics: with the paths after a panic.
vf() { # PROOF-DIR FOCUS RUN OUT
  case "$3" in
    # -allow_dead_code: with -focus, the functions not focused on would be reported as dead code.
    first) OPTS="-ignore_unwind_paths -wrapping_arithmetic -allow_dead_code" ;;
    panics) OPTS="-allow_dead_code" ;;
    *) stop "Run is neither first nor panics: $3" ;;
  esac
  ( cd "$1" && verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns $OPTS -focus "verified/$2" verified/lib.rs ) > "$4" 2>&1
}
rc() { # PROOF-DIR OUT: step 2 of the refinement check of ../smallsort.rs/verify.sh (the mutants change verified/ only)
  ( cd "$1" && refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs verified/lib.rs ) > "$2" 2>&1
}

# A mutant only counts if the proof without it passes with the same tools and options: the refinement check, and each function
# that a mutant focuses on, in the run that the mutant names.
rc "$PROOF" "$TMP/out" && grep -q '^No refinement errors found' "$TMP/out" \
  || { tail -n 20 "$TMP/out"; stop "The proof itself does not refine with-directives/."; }
DONE=" "
for M in mutants/${1:-}*.patch; do
  [ -e "$M" ] || stop "No mutant matches ${1:-}."
  [ "$(field Refused-by "$M")" = verifast ] || continue
  KEY="$(field Focus "$M")@$(field Run "$M")"
  case "$DONE" in *" $KEY "*) continue ;; esac
  vf "$PROOF" "$(field Focus "$M")" "$(field Run "$M")" "$TMP/out" || { tail -n 20 "$TMP/out"; stop "The proof itself is refused: $KEY."; }
  grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors: $KEY."
  DONE="$DONE$KEY "
done
echo "ok: without mutants, the proof passes: the refinement check, and $(echo $DONE | wc -w | tr -d ' ') function runs"

N=0
FAILED=0
for M in mutants/${1:-}*.patch; do
  NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FOCUS=$(field Focus "$M"); RUN=$(field Run "$M")
  [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
  rm -rf "$TMP/m"
  cp -R "$PROOF" "$TMP/m"
  patch -s -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../smallsort.rs."
  N=$((N + 1))
  case "$BY" in
    verifast)
      EXPECT=$(field Expect "$M")
      [ -n "$FOCUS" ] && [ -n "$EXPECT" ] || stop "$NAME: no focus or no expected message."
      if vf "$TMP/m" "$FOCUS" "$RUN" "$TMP/out"; then
        echo "FAIL $NAME: VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
      fi
      # -focus makes VeriFast verify only the function that the mutant changes, so an error is an error in it; a parse or type
      # error does not have the expected message.
      ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //')
      case "$ERR" in
        "$EXPECT"*) echo "ok   $NAME -- $(printf '%s' "$ERR" | cut -c 1-100)" ;;
        *) echo "FAIL $NAME: refused, but not with '$EXPECT': ${ERR:-no error line}"; tail -n 5 "$TMP/out"; FAILED=$((FAILED + 1)) ;;
      esac ;;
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
