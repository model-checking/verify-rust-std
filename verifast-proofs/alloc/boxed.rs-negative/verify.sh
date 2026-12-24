set -e

# Negative tests of the proof in ../boxed.rs: every mutant in mutants.txt breaks a contract or the code, and has to be refused by
# VeriFast while it verifies the function that the mutant changes; or, for a trusted lemma made stronger or the `own` definition made weaker (FUNCTION `verify.sh`),
# by ../boxed.rs/verify.sh, run on a copy of the proof (it needs VERIFAST_SOURCE as that script does). Like ../boxed.rs/verify.sh, this needs the VeriFast that
# ../boxed.rs/README.md names, on the PATH, with the toolchain's `bin` before any other `rustc`.
#
#   bash verify.sh [NAME-PREFIX]
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
PROOF=../boxed.rs
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

RUSTUP_TOOLCHAIN=$TOOLCHAIN rustc --crate-type proc-macro --edition 2024 --out-dir "$TMP" "$PROOF/safety-stub/safety.rs"
SAFETY=$(ls "$TMP"/libsafety.*)

# The options of ../boxed.rs/verify.sh, debug assertions on.
RUSTC_ARGS="--edition 2024 --crate-name alloc -C panic=unwind -C debug-assertions=on --extern safety=$SAFETY"
OPTIONS="-skip_specless_fns -allow_dead_code -allow_assume"

# A mutant only counts if the proof without it passes with the same tools and options.
(cd "$PROOF/verified" && verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS lib.rs) > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself is refused."; }
grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors."
echo "ok: the proof without mutants passes"

N=0
FAILED=0
cp -R "$PROOF/verified" "$TMP/m"
while IFS='|' read -r NAME FN LINE OLD NEW BREAKS; do
  case "$NAME" in ''|'#'*) continue ;; esac
  case "$NAME" in "${1:-}"*) ;; *) continue ;; esac
  [ -n "$BREAKS" ] || stop "$NAME: it does not say what it breaks."
  awk -v l="$LINE" -v o="$OLD" -v n="$NEW" '
    NR == l { i = index($0, o); if (i == 0) exit 1; $0 = substr($0, 1, i - 1) n substr($0, i + length(o)) }
    { print }' "$PROOF/verified/boxed.rs" > "$TMP/m/boxed.rs" || stop "$NAME: line $LINE of verified/boxed.rs does not have: $OLD"
  ! cmp -s "$PROOF/verified/boxed.rs" "$TMP/m/boxed.rs" || stop "$NAME: changes nothing."
  N=$((N + 1))
  if [ "$FN" = verify.sh ]; then
    # A stronger trusted lemma, or a weaker own definition. The same change is made in contracts.txt (on its line with the same
    # text), so that the pin of the own definition and the trusted lemmas is left to notice it, and ../boxed.rs/verify.sh runs on a copy of the proof
    # with the library where it looks for it.
    rm -rf "$TMP/w"; mkdir -p "$TMP/w/verifast-proofs/alloc"
    cp -R "$PROOF" "$TMP/w/verifast-proofs/alloc/boxed.rs"
    ln -s "$(cd ../../../library && pwd)" "$TMP/w/library"
    W=$TMP/w/verifast-proofs/alloc/boxed.rs
    cp "$TMP/m/boxed.rs" "$W/verified/boxed.rs"
    C=$(sed -n "${LINE}p" "$PROOF/verified/boxed.rs")
    awk -v c="$C" -v o="$OLD" -v n="$NEW" '
      !d && $0 == c { i = index($0, o); $0 = substr($0, 1, i - 1) n substr($0, i + length(o)); d = 1 }
      { print } END { if (!d) exit 1 }' "$PROOF/contracts.txt" > "$W/contracts.txt" || stop "$NAME: contracts.txt does not have line $LINE of verified/boxed.rs."
    if bash "$W/verify.sh" > "$TMP/out" 2>&1; then
      echo "FAIL $NAME: ../boxed.rs/verify.sh accepts it"; FAILED=$((FAILED + 1)); continue
    fi
    if ! grep -qxF '::error::The own definition and the trusted lemmas of verified/boxed.rs are not TRUSTED_LEMMAS.' "$TMP/out"; then
      echo "FAIL $NAME: refused for another reason: $(grep -m 1 '::error::' "$TMP/out")"; FAILED=$((FAILED + 1)); continue
    fi
    echo "ok   $NAME -- ../boxed.rs/verify.sh: the own definition and the trusted lemmas are not TRUSTED_LEMMAS"
    continue
  fi
  if (cd "$TMP/m" && verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS lib.rs) > "$TMP/out" 2>&1; then
    echo "FAIL $NAME: VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
  fi
  ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //' | cut -c 1-100)
  # The error has to come while VeriFast verifies the function that the mutant changes, or checks that function's contract against
  # the meaning of its types (for a safe function), not from parsing or type checking.
  LAST=$(awk '/: error: / { exit } /Verifying function |: Function prototype implementation check$/ { l = $0 } END { print l }' "$TMP/out")
  if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "'$FN'"; then
    echo "FAIL $NAME: refused for another reason: ${ERR:-no error line}; last function: ${LAST:-none}"; grep -A 3 ': error' "$TMP/out" | head -n 5
    FAILED=$((FAILED + 1)); continue
  fi
  echo "ok   $NAME -- $ERR"
done < mutants.txt
cp "$PROOF/verified/boxed.rs" "$TMP/m/boxed.rs"
[ "$N" -gt 0 ] || stop "No mutant matches ${1:-}."
echo "$((N - FAILED)) of $N mutants refused"
[ "$FAILED" = 0 ] || stop "$FAILED mutants were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
