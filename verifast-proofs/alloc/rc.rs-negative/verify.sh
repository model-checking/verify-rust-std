set -e

# Negative tests of the proof in ../rc.rs: every mutant in mutants.txt breaks a contract or the code, and has to be refused by
# VeriFast while it verifies the function that the mutant changes. Like ../rc.rs/verify.sh, this needs the VeriFast that
# ../rc.rs/README.md names, on the PATH, with the toolchain's `bin` before any other `rustc`.
#
#   bash verify.sh [NAME-PREFIX]

export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-nightly-2026-09-25}
VFTARGET=${VFTARGET:-aarch64-unknown-linux-gnu}

cd "$(dirname "$0")"
PROOF=../rc.rs
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# The options of ../rc.rs/verify.sh, debug assertions on.
RUSTC_ARGS="--edition 2021 -C panic=unwind -C debug-assertions=on --target $VFTARGET"
OPTIONS="-skip_specless_fns -allow_dead_code"

# A mutant only counts if the proof without it passes with the same tools and options.
verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$PROOF/verified/lib.rs" > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself is refused."; }
grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors."
echo "ok: the proof without mutants passes"

N=0
FAILED=0
while IFS='|' read -r NAME FN LINE OLD NEW BREAKS; do
  case "$NAME" in ''|'#'*) continue ;; esac
  case "$NAME" in "${1:-}"*) ;; *) continue ;; esac
  [ -n "$BREAKS" ] || stop "$NAME: it does not say what it breaks."
  rm -rf "$TMP/m"
  cp -R "$PROOF/verified" "$TMP/m"
  awk -v l="$LINE" -v o="$OLD" -v n="$NEW" '
    NR == l { i = index($0, o); if (i == 0) exit 1; $0 = substr($0, 1, i - 1) n substr($0, i + length(o)) }
    { print }' "$PROOF/verified/rc.rs" > "$TMP/m/rc.rs" || stop "$NAME: line $LINE of verified/rc.rs does not have: $OLD"
  ! cmp -s "$PROOF/verified/rc.rs" "$TMP/m/rc.rs" || stop "$NAME: changes nothing."
  N=$((N + 1))
  if verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$TMP/m/lib.rs" > "$TMP/out" 2>&1; then
    echo "FAIL $NAME: VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
  fi
  ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //' | cut -c 1-100)
  # The error has to come while VeriFast verifies the function that the mutant changes, not from parsing or type checking.
  LAST=$(awk '/: error: / { exit } /Verifying function / { l = $0 } END { print l }' "$TMP/out")
  if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "'$FN'"; then
    echo "FAIL $NAME: refused for another reason: ${ERR:-no error line}; last function: ${LAST:-none}"; tail -n 5 "$TMP/out"
    FAILED=$((FAILED + 1)); continue
  fi
  echo "ok   $NAME -- $ERR"
done < mutants.txt
[ "$N" -gt 0 ] || stop "No mutant matches ${1:-}."
echo "$((N - FAILED)) of $N mutants refused"
[ "$FAILED" = 0 ] || stop "$FAILED mutants were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
