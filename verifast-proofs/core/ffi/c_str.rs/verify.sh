set -e

# Challenge 13 (CStr). Put the `bin` directory of the VeriFast named in README.md on the PATH, and the `bin` directory of
# the Rust toolchain that this VeriFast uses (nightly-2026-09-25) before it: `rustc` below is that one. The proof is for
# aarch64-unknown-linux-gnu, where c_char is u8.
VFTARGET=${VFTARGET:-aarch64-unknown-linux-gnu}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

rustc --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

# original/ffi/c_str.rs is the library's file, unchanged.
diff original/ffi/c_str.rs ../../../../library/core/src/ffi/c_str.rs || stop "original/ffi/c_str.rs differs from library/core/src/ffi/c_str.rs."
echo "ok: original/ffi/c_str.rs is library/core/src/ffi/c_str.rs"

# The code of verified/ffi/c_str.rs, without comments and ghost code, differs from original/ only as verified-differences.txt says.
runtime_text() { sed -E -e 's|/\*@[^@]*@\*/||g' -e '/\/\*@/,/@\*\//d' "$1" | sed -E -e 's|[[:space:]]*//.*$||' -e '/^[[:space:]]*$/d'; }
runtime_text original/ffi/c_str.rs > "$TMP/original"
runtime_text verified/ffi/c_str.rs > "$TMP/verified"
patch -s -o "$TMP/patched" "$TMP/original" verified-differences.txt || stop "verified-differences.txt does not fit original/ffi/c_str.rs."
diff "$TMP/patched" "$TMP/verified" || stop "verified/ffi/c_str.rs differs from original/ in another way than verified-differences.txt says."
echo "ok: the code differs from the library's only as verified-differences.txt says"

# The four copies have the bodies of the library's methods.
body() { runtime_text "$1" | awk -v f="$2" 'index($0, "fn " f "(") {p = 1; next} p && /^    }$/ {exit} p && /^        / {print}'; }
for FN in as_ptr count_bytes is_empty to_bytes_with_nul; do
  body original/ffi/c_str.rs "$FN" > "$TMP/body"
  [ -s "$TMP/body" ] || stop "Not found in the library: $FN"
  body verified/ffi/c_str.rs "${FN}__VeriFast_copy" | diff "$TMP/body" - || stop "The copy of $FN differs from the library's body."
done
echo "ok: the four copies have the library's bodies"

OUT=$TMP/out
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2024 -C panic=unwind -C debug-assertions=$DEBUG --extern safety=$SAFETY --target $VFTARGET"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_dead_code verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses (debug assertions $DEBUG)."; }
  grep -q '^0 errors found (237 statements verified)' "$OUT" || stop "Not 0 errors and 237 statements (debug assertions $DEBUG)."
  for FN in "ffi::c_str::strlen" "ffi::c_str::CStr::as_ptr__VeriFast_copy" "ffi::c_str::CStr::count_bytes__VeriFast_copy" \
            "ffi::c_str::CStr::is_empty__VeriFast_copy" "ffi::c_str::CStr::to_bytes_with_nul__VeriFast_copy"; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
  done
  echo "debug assertions $DEBUG: $(grep '^0 errors found' "$OUT")"
done
echo "ALL CHECKS PASSED"
