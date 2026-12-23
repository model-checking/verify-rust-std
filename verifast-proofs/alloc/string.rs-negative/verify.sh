set -e

export VFVERSION=26.10

# Negative tests of the proof in ../string.rs: every patch in mutants/ breaks the proof or the code, and has to be refused by
# VeriFast while it verifies the function that the patch names. Each patch says in its header what it breaks.
#
# Like ../string.rs/verify.sh, this needs the VeriFast that ../string.rs/build-verifast.sh builds, so it is not yet called from
# check-verifast-proofs-negative.sh. Put its `bin` directory on the PATH. TOOLCHAIN is the Rust toolchain that this VeriFast
# uses. JOBS mutants are checked at a time (default: the number of processors).
#
#   bash verify.sh [NAME-PREFIX]
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}
export TOOLCHAIN

cd "$(dirname "$0")"
PROOF=../string.rs
OPTIONS="-skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code"
stop() { echo "::error::$1"; exit 1; }
field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

# One mutant: bash verify.sh --one SYSROOT MUTANT WORKDIR. Prints one line, "ok   ..." or "FAIL ...".
if [ "${1:-}" = "--one" ]; then
  SYSROOT=$2; M=$3; WORK=$4
  NAME=$(field Mutant "$M"); FN=$(field Function "$M"); BY=$(field Refused-by "$M")
  [ "mutants/$NAME.patch" = "$M" ] || { echo "FAIL $M: the header names another mutant"; exit 0; }
  [ "$BY" = verifast ] && [ -n "$FN" ] || { echo "FAIL $NAME: the header needs Refused-by: verifast and a Function"; exit 0; }
  rm -rf "$WORK"; cp -R "$PROOF/verified" "$WORK"
  patch -s -d "$WORK" -p1 < "$M" || { echo "FAIL $NAME: the patch does not apply to ../string.rs/verified"; exit 0; }
  RUSTC_ARGS="--edition 2021 --cfg test --sysroot $SYSROOT -C debug-assertions=on"
  if verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$WORK/lib.rs" > "$WORK.out" 2>&1; then
    echo "FAIL $NAME: VeriFast accepts it"; exit 0
  fi
  ERR=$(grep -m 1 ': error: ' "$WORK.out" | sed -e 's/^.*: error: //' | cut -c 1-100)
  # The error has to come while VeriFast verifies the function that the mutant changes, not from parsing or type checking.
  LAST=$(awk '/: error: / { exit } /Verifying function / { l = $0 } END { print l }' "$WORK.out")
  if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "Verifying function '$FN'"; then
    echo "FAIL $NAME: refused for another reason: ${ERR:-no error line}; last function: ${LAST:-none}"; exit 0
  fi
  echo "ok   $NAME -- $ERR"
  exit 0
fi

TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
bash "$PROOF/sysroot/build-sysroot.sh" "$TMP/sysroot" > "$TMP/sysroot.log" 2>&1 || { tail -n 20 "$TMP/sysroot.log"; stop "The sysroot could not be built."; }

# A mutant only counts if the proof without it passes with the same tools and options.
RUSTC_ARGS="--edition 2021 --cfg test --sysroot $TMP/sysroot -C debug-assertions=on"
verifast -rustc_args "$RUSTC_ARGS" $OPTIONS "$PROOF/verified/lib.rs" > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself is refused."; }
grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors."
echo "ok: the proof without mutants passes"

ls mutants/${1:-}*.patch > "$TMP/list" 2> /dev/null || stop "No mutant matches ${1:-}."
JOBS=${JOBS:-$(getconf _NPROCESSORS_ONLN 2> /dev/null || echo 2)}
n=0
while IFS= read -r M; do
  n=$((n + 1)); echo "$M $TMP/w$n"
done < "$TMP/list" | xargs -P "$JOBS" -L 1 bash verify.sh --one "$TMP/sysroot" > "$TMP/results"
sort -k 2 "$TMP/results"
N=$(wc -l < "$TMP/list" | tr -d ' ')
OK=$(grep -c '^ok ' "$TMP/results" || true)
[ "$(wc -l < "$TMP/results" | tr -d ' ')" = "$N" ] || stop "Not every mutant gave a result."
echo "$OK of $N mutants refused"
[ "$OK" = "$N" ] || stop "$((N - OK)) mutants were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
