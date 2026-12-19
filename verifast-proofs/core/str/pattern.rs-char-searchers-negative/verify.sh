set -e

export VFVERSION=26.10

# Negative tests of the proof in ../pattern.rs-char-searchers: every patch in mutants/ breaks the proof or the code, and has to be
# refused. Each patch says in its header what it breaks, which copy of the proof it changes (verified/ or verified-unwind/),
# which declaration VeriFast checks (Focus), with which extra option (none at present: every declaration is checked with its
# paths after a panic), which tool has to refuse it, and, for VeriFast, the start of the expected message.
#
# Like ../pattern.rs-char-searchers/verify.sh, this needs the changed VeriFast that ../pattern.rs-char-searchers/README.md names,
# so it is not called from check-verifast-proofs-negative.sh: with release 26.10 every mutant would fail for the wrong reason. It is
# run by .github/workflows/verifast-challenge-20.yml. Put the `bin` directory of that VeriFast on the PATH.
#
#   bash verify.sh [NAME-PREFIX]
#
# The proof is for aarch64 without NEON. On another host, run with VFTARGET=aarch64-unknown-linux-gnu.

cd "$(dirname "$0")"
PROOF=../pattern.rs-char-searchers
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

# The options of verify-panics.sh: one declaration at a time (-focus), paths after a panic included, overflow checks on.
vf() { # COPY-DIR FOCUS OPTIONS OUT
  verifast -rustc_args "$RUSTC_ARGS -C panic=unwind -C overflow-checks=on" -skip_specless_fns -allow_assume -allow_dead_code \
    $3 -focus "$1/$2" "$1/lib.rs" > "$4" 2>&1
}
rc() { # VERIFIED-DIR OUT: the refinement check of ../pattern.rs-char-searchers/verify.sh
  refinement-checker --rustc-args "$RUSTC_ARGS" "$PROOF/original/lib.rs" "$1/lib.rs" > "$2" 2>&1
}

N=0
FAILED=0
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2021 -C target-feature=-neon${VFTARGET:+ --target $VFTARGET} -C debug-assertions=$DEBUG"

  # A mutant only counts if the proof without it passes with the same tools and options: each declaration that a mutant
  # focuses on is first checked without mutants.
  rc "$PROOF/verified" "$TMP/out" && grep -q '^No refinement errors found' "$TMP/out" \
    || { tail -n 20 "$TMP/out"; stop "The proof itself does not refine original/ (debug assertions $DEBUG)."; }
  DONE=" "
  for M in mutants/${1:-}*.patch; do
    [ -e "$M" ] || stop "No mutant matches ${1:-}."
    [ "$(field Refused-by "$M")" = verifast ] || continue
    KEY="$(field Copy "$M"):$(field Focus "$M"):$(field Options "$M")"
    case "$DONE" in *" $KEY "*) continue ;; esac
    vf "$PROOF/$(field Copy "$M")" "$(field Focus "$M")" "$(field Options "$M")" "$TMP/out" \
      || { tail -n 20 "$TMP/out"; stop "The proof itself is refused: $KEY (debug assertions $DEBUG)."; }
    grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors: $KEY (debug assertions $DEBUG)."
    DONE="$DONE$KEY "
  done
  echo "ok: without mutants, the proof passes (debug assertions $DEBUG): the refinement check, and $(echo $DONE | wc -w | tr -d ' ') declarations"

  for M in mutants/${1:-}*.patch; do
    NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); COPY=$(field Copy "$M"); FOCUS=$(field Focus "$M")
    [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
    rm -rf "$TMP/m"
    cp -R "$PROOF" "$TMP/m"
    # Exactly where it says: where several methods have the same lines around them (macro bodies), a patch that applies with an
    # offset could change another method than the one that VeriFast then checks.
    APPLIED=$(patch -F 0 -d "$TMP/m" -p1 < "$M" 2>&1) || stop "$NAME: the patch does not apply to ../pattern.rs-char-searchers."
    case "$APPLIED" in *offset*|*fuzz*) stop "$NAME: the patch applies only with an offset; make it again against the proof." ;; esac
    N=$((N + 1))
    case "$BY" in
      verifast)
        EXPECT=$(field Expect "$M")
        [ -n "$COPY" ] && [ -n "$FOCUS" ] && [ -n "$EXPECT" ] || stop "$NAME: no copy, focus or expected message."
        if vf "$TMP/m/$COPY" "$FOCUS" "$(field Options "$M")" "$TMP/out"; then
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
        if rc "$TMP/m/verified" "$TMP/out" || grep -q '^No refinement errors found' "$TMP/out"; then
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
