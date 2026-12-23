set -e

# Negative tests of ../c_str.rs: every mutant in mutants/ must be refused by VeriFast while it verifies the function named in its
# header. Same PATH as ../c_str.rs/verify.sh. Give a prefix (e.g. M-) to run some of them.
export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-nightly-2026-09-25}
VFTARGET=aarch64-unknown-linux-gnu # as in ../c_str.rs/verify.sh: c_char is u8 there

cd "$(dirname "$0")"
PROOF=../c_str.rs
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# The proc macro is built from the safety.rs that ../c_str.rs/verify.sh pins (a proc macro could rewrite the bodies VeriFast
# verifies, and so make a mutant pass or fail for a reason of its own).
PIN=$(sed -n 's/^SAFETY_STUB_SHA256=\([0-9a-f]\{64\}\)$/\1/p' "$PROOF/verify.sh")
HASH=$(if command -v sha256sum > /dev/null; then sha256sum; else shasum -a 256; fi < "$PROOF/safety-stub/safety.rs" | awk '{ print $1 }')
[ -n "$PIN" ] && [ "$HASH" = "$PIN" ] && [ "$(cd "$PROOF/safety-stub" && find . ! -type d)" = "./safety.rs" ] || stop "$PROOF/safety-stub/ is not the safety.rs that ../c_str.rs/verify.sh pins."
rustc --crate-type proc-macro --out-dir "$TMP" "$PROOF/safety-stub/safety.rs"
SAFETY=$(ls "$TMP"/libsafety.*)

RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=on --extern safety=$SAFETY --target $VFTARGET"
# -allow_assume as in ../c_str.rs/verify.sh, which checks that the lines with an assume are those of its
# expected-assume-lines.txt (the one assume_correct is on c_strlen__VeriFast_trusted).
OPTIONS="-skip_specless_fns -allow_dead_code -allow_assume"

# The proof without mutants has to pass with the same options; otherwise a mutant could fail for a reason of its own.
verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$PROOF/verified/lib.rs" > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "The proof itself is refused."; }
grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors."
echo "ok: the proof without mutants passes"

field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

N=0
FAILED=0
for M in mutants/${1:-}*.patch; do
  [ -e "$M" ] || stop "No mutant matches ${1:-}."
  NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FN=$(field Function "$M")
  [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
  [ "$BY" = verifast ] || stop "$NAME: Refused-by is not verifast."
  [ -n "$FN" ] || stop "$NAME: no function named."
  rm -rf "$TMP/m"
  cp -R "$PROOF/verified" "$TMP/m"
  # GNU patch takes a hunk with less context after the change than before it to be at the end of the file, and without fuzz it
  # then refuses it (BSD patch applies it). So every hunk has as many context lines after its change as before it. An empty
  # line in a hunk is an empty context line.
  awk '/^@@/ { if (h && b != a) bad = 1; h = 1; b = 0; a = 0; ch = 0; next }
       h && /^[-+]/ { ch = 1; next }
       h && (/^ / || /^$/) { if (ch) a++; else b++ }
       END { if (!h || b != a) bad = 1; exit bad }' "$M" || stop "$NAME: a hunk has not as many context lines after its change as before it."
  # No fuzz: a hunk must match its context exactly, or it could land in another function with the same lines.
  patch -s -F 0 -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../c_str.rs/verified."
  N=$((N + 1))
  if verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS "$TMP/m/lib.rs" > "$TMP/out" 2>&1; then
    echo "FAIL $NAME: VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
  fi
  ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //' | cut -c 1-100)
  LAST=$(awk '/: error: / { exit } /Verifying function / { l = $0 } END { print l }' "$TMP/out")
  if [ -z "$ERR" ] || ! printf '%s\n' "$LAST" | grep -qF -- "'$FN'"; then
    echo "FAIL $NAME: refused for another reason: ${ERR:-no error line}; last function: ${LAST:-none}"; tail -n 5 "$TMP/out"
    FAILED=$((FAILED + 1)); continue
  fi
  echo "ok   $NAME -- $ERR"
done
echo "$((N - FAILED)) of $N mutants refused"
[ "$FAILED" = 0 ] || stop "$FAILED mutants were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
