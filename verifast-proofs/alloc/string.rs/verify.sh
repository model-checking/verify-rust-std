set -e

export VFVERSION=26.10

# Checks the Challenge 10 proof (README.md). This proof needs VeriFast changes that are not yet in a released VeriFast, so it
# is not called from check-verifast-proofs.sh. Put the `bin` directory of the VeriFast that build-verifast.sh builds on the
# PATH. TOOLCHAIN is the Rust toolchain that this VeriFast uses; it needs the rust-src component (for the sysroot).
# VFTARGET, if set, is the target to verify for (for example x86_64-unknown-linux-gnu); the default is the host.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}
export TOOLCHAIN VFTARGET

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# original/string.rs is the library's file, unchanged. lib.rs is the same in original/ and verified/.
diff original/string.rs ../../../library/alloc/src/string.rs || stop "original/string.rs differs from library/alloc/src/string.rs."
diff original/lib.rs verified/lib.rs || stop "original/lib.rs and verified/lib.rs differ."
echo "ok: original/string.rs is library/alloc/src/string.rs, and lib.rs is the same in original/ and verified/"

# The sysroot: core, alloc and an empty compiler_builtins from the toolchain's rust-src, with sysroot/rust-src-2026-09-25.patch.
bash sysroot/build-sysroot.sh "$TMP/sysroot" > "$TMP/sysroot.log" 2>&1 || { tail -n 20 "$TMP/sysroot.log"; stop "The sysroot could not be built."; }
echo "ok: sysroot built"

OPTIONS="-skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code"
OUT=$TMP/out

# The functions of the challenge that are verified (14 of 15; README.md says why remove_matches is not), and the Drop impls
# that they run.
FUNCTIONS="string::String::insert
string::String::insert_str
string::String::split_off
string::String::leak
string::String::pop
string::String::remove
string::String::drain
string::<string::Drain<'_> as core::ops::Drop>::drop
string::String::replace_range
string::String::into_boxed_str
string::String::retain
string::<string::String::retain::SetLenOnDrop<'a> as core::ops::Drop>::drop
string::String::from_utf16le
string::String::from_utf16be
string::String::from_utf16le_lossy
string::String::from_utf16be_lossy"

for DEBUG in on off; do
  case $DEBUG in on) STATEMENTS=1726 ;; off) STATEMENTS=1715 ;; esac
  RUSTC_ARGS="--edition 2021 --cfg test --sysroot $TMP/sysroot -C debug-assertions=$DEBUG${VFTARGET:+ --target $VFTARGET}"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" $OPTIONS verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || { tail -n 3 "$OUT"; stop "Not 0 errors and $STATEMENTS statements (debug assertions $DEBUG)."; }
  echo "debug assertions $DEBUG: $(grep '^0 errors found' "$OUT")"

  # -skip_specless_fns skips a function without a contract. So each function of the challenge must be among those verified.
  N=0
  while IFS= read -r FN; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
    N=$((N + 1))
  done <<< "$FUNCTIONS"
  [ "$N" = 16 ] || stop "The list has $N functions instead of 16."
  echo "ok: the 14 functions of the challenge, and the 2 Drop impls they run, are verified"

  # The one implementation that VeriFast does not check belongs to remove_matches, which is not claimed.
  UNCHECKED=$(grep 'UNCHECKED implementations' "$OUT" || true)
  [ "$UNCHECKED" = "WARNING: 1 UNCHECKED implementations: generic code relies on a promise in the trait fn's contract that nobody checked for <&'b string::String as core::str::pattern::Pattern>::into_searcher" ] \
    || stop "Unexpected unchecked implementations: $UNCHECKED"

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done

# What is assumed in the proof itself (README.md, "Trusted"): three functions with assume_correct (String's Index, Deref and
# DerefMut), and four `assume(false)`: the bodies of the lemmas S9 and String_retain_permit_create, and two safety proofs.
# The retain permit is made in one place only, in String::retain.
# Every whole-word token `assume` or `assume_correct` is counted, whatever follows it (a space, a line break, a comment), so
# that no other spelling of an assumption goes unnoticed. In string.rs one `assume` is in a comment.
tokens() { grep -ow "$1" "$2" | wc -l | tr -d ' '; }
check_assumptions() {
  [ "$(tokens assume_correct "$1/string.rs")" = 4 ] || return 1   # 3 uses and 1 comment
  [ "$(grep -c '^ *//@ assume_correct$' "$1/string.rs")" = 3 ] || return 1
  [ "$(tokens assume "$1/string.rs")" = 5 ] || return 1           # 4 uses and 1 comment
  [ "$(tokens assume "$1/lib.rs")" = 0 ] && [ "$(tokens assume_correct "$1/lib.rs")" = 0 ] || return 1
  [ "$(grep -c 'String_retain_permit_create(' "$1/string.rs")" = 2 ] || return 1
}
check_assumptions verified || stop "The assumptions in verified/ are not those that README.md lists (see the counts above)."
# Self-test of the count: insert's last ghost step replaced by `assume (false)`, with a space, has to be noticed.
mkdir "$TMP/selftest"
cp verified/lib.rs "$TMP/selftest/lib.rs"
awk '!s && index($0, "pub fn insert(&mut self, idx: usize, ch: char)") { s = 1 }
  s && !d && $0 == "        //@ close <String>.own(t, *self);" { print "        //@ assume (false);"; d = 1; next } { print }
  END { if (!d) exit 1 }' verified/string.rs > "$TMP/selftest/string.rs" || stop "Self-test: the line to replace in insert was not found."
if check_assumptions "$TMP/selftest"; then stop "Self-test: an \`assume (false)\` in insert was not noticed."; fi
echo "ok: three assumed functions, four assumed lemma or safety-proof bodies, one place that makes the retain permit (self-test ok)"
echo "ALL CHECKS PASSED"
