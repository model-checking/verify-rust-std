set -e

# Negative tests of the proof in ../mod.rs: every patch in mutants/ breaks the proof or the code, and has to be refused.
# Each patch says in its header what it breaks, which tool has to refuse it, and, for VeriFast, in which function.
# P- mutants break a contract (a false postcondition, or a precondition wider than the library's safety condition);
# C- mutants plant a bug in the code.
#
# Like ../mod.rs/verify.sh, this needs the VeriFast that ../mod.rs/build-verifast.sh builds. Put its `bin`
# directory on the PATH. TOOLCHAIN is the Rust toolchain that this VeriFast uses.
#
#   bash verify.sh [NAME-PREFIX]
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
PROOF=../mod.rs
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
export RUSTUP_TOOLCHAIN=$TOOLCHAIN

# The options of ../mod.rs/verify.sh (with the paths after a panic), debug assertions on.
RUSTC_ARGS="--edition 2024 --cfg test -C panic=unwind -C debug-assertions=on"
OPTIONS="-skip_specless_fns -allow_assume -allow_dead_code"

# A mutant only counts if the proof without it passes with the same tools and options.
verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$PROOF/verified/lib.rs" > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself is refused."; }
grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors."
refinement-checker --rustc-args "$RUSTC_ARGS" "$PROOF/original/lib.rs" "$PROOF/verified/lib.rs" > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself does not refine original/."; }
echo "ok: the proof without mutants passes"

field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

N=0
FAILED=0
for M in mutants/${1:-}*.patch; do
  [ -e "$M" ] || stop "No mutant matches ${1:-}."
  NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FN=$(field Function "$M")
  [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
  rm -rf "$TMP/m"
  cp -R "$PROOF/verified" "$TMP/m"
  patch -s -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../mod.rs/verified."
  N=$((N + 1))
  case "$BY" in
    verifast)
      [ -n "$FN" ] || stop "$NAME: no function named."
      # Refused with debug assertions on and with them off: a debug_assert! must not be what refuses it.
      RESULT=""
      for DEBUG in on off; do
        ARGS="--edition 2024 --cfg test -C panic=unwind -C debug-assertions=$DEBUG"
        if verifast -verbose 1 -rustc_args "$ARGS" $OPTIONS "$TMP/m/lib.rs" > "$TMP/out" 2>&1; then
          RESULT="FAIL $NAME: VeriFast accepts it (debug assertions $DEBUG)"; break
        fi
        ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //' | cut -c 1-90)
        # The error has to come while VeriFast verifies the function that the mutant changes, not from parsing or type checking.
        LAST=$(awk '/: error: / { exit } /Verifying function / { l = $0 } END { print l }' "$TMP/out")
        if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "$FN'"; then
          RESULT="FAIL $NAME: refused for another reason (debug assertions $DEBUG): ${ERR:-no error line}; last function: ${LAST:-none}"; break
        fi
        RESULT="$RESULT [$DEBUG] $ERR"
      done
      case "$RESULT" in FAIL*) echo "$RESULT"; tail -n 5 "$TMP/out"; FAILED=$((FAILED + 1)); continue ;; esac
      echo "ok   $NAME --$RESULT" ;;
    refinement-checker)
      if refinement-checker --rustc-args "$RUSTC_ARGS" "$PROOF/original/lib.rs" "$TMP/m/lib.rs" > "$TMP/out" 2>&1 || grep -q '^No refinement errors found' "$TMP/out"; then
        echo "FAIL $NAME: the refinement checker accepts it"; FAILED=$((FAILED + 1)); continue
      fi
      echo "ok   $NAME -- refinement checker: $(grep -m 1 -i 'error' "$TMP/out" | cut -c 1-100)" ;;
    *) stop "$NAME: Refused-by is neither verifast nor refinement-checker." ;;
  esac
done
echo "$((N - FAILED)) of $N mutants refused"
[ "$FAILED" = 0 ] || stop "$FAILED mutants were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
