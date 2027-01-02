set -e

export VFVERSION=26.10

# Negative tests of the proof in ../node.rs: every patch in mutants/ breaks the proof or the code, and has to be refused. Each
# patch says in its header what it breaks, which declaration VeriFast checks (Focus), which tool has to refuse it, and, for
# VeriFast, the start of the expected message.
#
# Like ../node.rs/verify.sh, this needs the changed VeriFast that ../node.rs/README.md names, so it is not called from
# check-verifast-proofs-negative.sh: with release 26.10 every mutant would fail for the wrong reason. It is run by
# .github/workflows/verifast-challenge-4.yml. Put the `bin` directory of that VeriFast on the PATH.
#
#   bash verify.sh [NAME-PREFIX]

cd "$(dirname "$0")"
PROOF=$(cd ../node.rs && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

# The options of ../node.rs/verify.sh, on one declaration at a time (-focus).
vf() { # PROOF-DIR FOCUS OUT
  ( cd "$1" && verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_dead_code -track_ref_mut \
      -focus "verified/$2" verified/lib.rs ) > "$3" 2>&1
}
rc() { # PROOF-DIR OUT: step 2 of the refinement check of ../node.rs/verify.sh (the mutants change verified/ only)
  ( cd "$1" && refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs verified/lib.rs ) > "$2" 2>&1
}

N=0
FAILED=0
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C debug-assertions=$DEBUG${VFTARGET:+ --target $VFTARGET}"

  # A mutant only counts if the proof without it passes with the same tools and options: the refinement check, and each
  # declaration that a mutant focuses on.
  rc "$PROOF" "$TMP/out" && grep -q '^No refinement errors found' "$TMP/out" \
    || { tail -n 20 "$TMP/out"; stop "The proof itself does not refine with-directives/ (debug assertions $DEBUG)."; }
  DONE=" "
  for M in mutants/${1:-}*.patch; do
    [ -e "$M" ] || stop "No mutant matches ${1:-}."
    [ "$(field Refused-by "$M")" = verifast ] || continue
    FOCUS=$(field Focus "$M")
    case "$DONE" in *" $FOCUS "*) continue ;; esac
    vf "$PROOF" "$FOCUS" "$TMP/out" || { tail -n 20 "$TMP/out"; stop "The proof itself is refused: $FOCUS (debug assertions $DEBUG)."; }
    grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors: $FOCUS (debug assertions $DEBUG)."
    DONE="$DONE$FOCUS "
  done
  echo "ok: without mutants, the proof passes (debug assertions $DEBUG): the refinement check, and $(echo $DONE | wc -w | tr -d ' ') declarations"

  for M in mutants/${1:-}*.patch; do
    NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FOCUS=$(field Focus "$M")
    [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
    rm -rf "$TMP/m"
    cp -R "$PROOF" "$TMP/m"
    patch -s -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../node.rs."
    N=$((N + 1))
    case "$BY" in
      verifast)
        EXPECT=$(field Expect "$M")
        [ -n "$FOCUS" ] && [ -n "$EXPECT" ] || stop "$NAME: no focus or no expected message."
        if vf "$TMP/m" "$FOCUS" "$TMP/out"; then
          echo "FAIL $NAME ($DEBUG): VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
        fi
        # -focus makes VeriFast verify only the declaration that the mutant changes, so an error is an error in it; a parse
        # or type error does not have the expected message.
        ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //')
        case "$ERR" in
          "$EXPECT"*) echo "ok   $NAME ($DEBUG) -- $(printf '%s' "$ERR" | cut -c 1-100)" ;;
          *) echo "FAIL $NAME ($DEBUG): refused, but not with '$EXPECT': ${ERR:-no error line}"; tail -n 5 "$TMP/out"; FAILED=$((FAILED + 1)) ;;
        esac ;;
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
