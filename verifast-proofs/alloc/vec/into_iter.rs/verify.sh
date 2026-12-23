set -e

# Challenge 24 (vec::IntoIter), first stage. Put the `bin` directory of VeriFast branch merged-oldx-2026-12-18
# (commit cfc70522 of https://github.com/tonygair/verifast) on the PATH. TOOLCHAIN is the Rust toolchain of that VeriFast.
#
# The crate is built with `--cfg no_global_oom_handling`: `impl Clone for IntoIter` calls alloc's `[T]::to_vec_in`, whose
# result is alloc's own Vec, so the library's file does not compile in a crate of its own otherwise. That cfg also leaves
# out `forget_allocation_drop_remaining` and `into_vecdeque` (see README.md).
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

rustc "+$TOOLCHAIN" --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

diff original/vec/into_iter.rs ../../../../library/alloc/src/vec/into_iter.rs || stop "original/vec/into_iter.rs differs from library/alloc/src/vec/into_iter.rs."
diff original/raw_vec.rs ../../../../library/alloc/src/raw_vec/mod.rs || stop "original/raw_vec.rs differs from library/alloc/src/raw_vec/mod.rs."
diff original/raw_vec.rs verified/raw_vec.rs || stop "verified/raw_vec.rs should be the library's, unchanged."
echo "ok: the originals are the library's files"

if grep -nE '(^|[^_[:alnum:]])assume(_correct)?\(' verified/vec/into_iter.rs; then stop "An assume statement."; fi

for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 --cfg no_global_oom_handling -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY"
  verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume verified/lib.rs > "$TMP/out" 2>&1 || { tail -n 20 "$TMP/out"; stop "VeriFast refuses (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$TMP/out"
  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$TMP/refinement" 2>&1 || { tail -n 20 "$TMP/refinement"; stop "verified/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/refinement" || stop "The refinement checker did not report success (debug assertions $DEBUG)."
done
echo "ALL CHECKS PASSED"
