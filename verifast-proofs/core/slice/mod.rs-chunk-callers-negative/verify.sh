set -e

# Negative tests of the proof in ../mod.rs-chunk-callers: every mutant in mutants.txt breaks a contract or the code, and has to be
# refused by VeriFast while it verifies the function that the mutant changes. Like ../mod.rs-chunk-callers/verify.sh, this needs the
# VeriFast that ../mod.rs/README.md names, on the PATH, with the toolchain's `bin` before any other `rustc`. The mutants of the
# linked spec file (changed signature lines, changed req and ens lines, an extra lemma) are in ../mod.rs-chunk-callers/verify.sh
# and ../mod.rs-callers/verify.sh, which refuse them by the byte-for-byte check, since VeriFast accepts some of them.
#
#   bash verify.sh [NAME-PREFIX]
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
PROOF=../mod.rs-chunk-callers
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# The options of ../mod.rs-chunk-callers/verify.sh, debug assertions on.
RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=on -C overflow-checks=on"
LINKED=$(cd ../mod.rs-callers && pwd)/linked.rsspec
OPTIONS="-skip_specless_fns -ignore_unwind_paths -extern_spec std=$LINKED"

# A mutant only counts if the proof without it passes with the same tools and options.
verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$PROOF/verified/lib.rs" > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself is refused."; }
grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors."
echo "ok: the proof without mutants passes"

N=0
FAILED=0
while IFS= read -r ROW; do
  case "$ROW" in ''|'#'*) continue ;; esac
  # Exactly six fields: a | inside OLD or NEW would shift them.
  [ "$(printf '%s' "$ROW" | awk -F'|' '{ print NF }')" = 6 ] || stop "Not six fields: $ROW"
  IFS='|' read -r NAME FN LINE OLD NEW BREAKS <<EOF
$ROW
EOF
  case "$NAME" in "${1:-}"*) ;; *) continue ;; esac
  [ -n "$BREAKS" ] || stop "$NAME: it does not say what it breaks."
  rm -rf "$TMP/m"
  cp -R "$PROOF/verified" "$TMP/m"
  awk -v l="$LINE" -v o="$OLD" -v n="$NEW" '
    BEGIN { gsub(/\\/, "\\\\", n) }
    NR == l { i = index($0, o); if (i == 0) exit 1; $0 = substr($0, 1, i - 1) n substr($0, i + length(o)) }
    { print }' "$PROOF/verified/lib.rs" > "$TMP/m/lib.rs" || stop "$NAME: line $LINE of verified/lib.rs does not have: $OLD"
  ! cmp -s "$PROOF/verified/lib.rs" "$TMP/m/lib.rs" || stop "$NAME: changes nothing."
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
