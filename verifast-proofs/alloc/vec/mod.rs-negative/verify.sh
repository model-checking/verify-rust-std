set -e -x

export VFVERSION=26.10

. ../../../setup-verifast-home
if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

if [[ "$(uname)" == "Darwin" ]]; then
  SO_EXT="dylib"
else
  SO_EXT="so"
fi

rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety \
  -o "$STAGE/libsafety.$SO_EXT" ../mod.rs/safety_stub.rs

ALLOC_SRC="../../../../library/alloc/src"
VF_ORIG="$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original"

stage_tree() {
  local dst="$1"
  mkdir -p "$dst/boxed" "$dst/collections/vec_deque" "$dst/raw_vec" "$dst/vec"
  cp ../mod.rs/lib.rs "$dst/lib.rs"
  for f in alloc.rs borrow.rs boxed.rs fmt.rs intrinsics.rs macros.rs panicking.rs slice.rs str.rs string.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/$f" > "$dst/$f"
  done
  for f in "$VF_ORIG/boxed/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/boxed/$(basename "$f")"
  done
  sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/collections/mod.rs" > "$dst/collections/mod.rs"
  for f in "$VF_ORIG/collections/vec_deque/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/collections/vec_deque/$(basename "$f")"
  done
  cp "$ALLOC_SRC/raw_vec/mod.rs" "$dst/raw_vec/mod.rs"
  for f in "$ALLOC_SRC/vec/"*.rs; do
    base="$(basename "$f")"
    case "$base" in
      verify*.rs) ;;
      *) cp "$f" "$dst/vec/$base" ;;
    esac
  done
}

stage_tree "$STAGE/original"
cp ../mod.rs/original/vec_mod.rs "$STAGE/original/vec/mod.rs"
cp ../mod.rs/original/spec_extend_with.rs "$STAGE/original/vec/spec_extend_with.rs"
cp ../mod.rs/original/set_len_on_drop.rs "$STAGE/original/vec/set_len_on_drop.rs"

cp -a "$STAGE/original" "$STAGE/with-directives"
cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STAGE/with-directives/raw_vec/mod.rs"
cp ../mod.rs/with-directives/spec_extend_with.rs "$STAGE/with-directives/vec/spec_extend_with.rs"

cp -a "$STAGE/with-directives" "$STAGE/verified_base"
cp ../mod.rs/verified/raw_vec_mod.rs "$STAGE/verified_base/raw_vec/mod.rs"
cp ../mod.rs/verified/vec_mod.rs "$STAGE/verified_base/vec/mod.rs"
cp ../mod.rs/verified/spec_extend_with.rs "$STAGE/verified_base/vec/spec_extend_with.rs"
cp ../mod.rs/verified/set_len_on_drop.rs "$STAGE/verified_base/vec/set_len_on_drop.rs"

RUSTC_ARGS="--crate-name alloc --edition 2024 --extern safety=$STAGE/libsafety.$SO_EXT"

# ---- Negative Test 1: 1-line OOB UB mutant in Vec::extend_desugared ----
cp -a "$STAGE/verified_base" "$STAGE/mut_extend_desugared"
python3 - "$STAGE/mut_extend_desugared/vec/mod.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
anchor = "fn extend_desugared"
old = "let dst = base_ptr.add(len);"
new = "let dst = base_ptr.add(len + 1);"
pos = txt.index(anchor)
idx = txt.index(old, pos)
txt = txt[:idx] + new + txt[idx + len(old):]
open(p, "w").write(txt)
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_extend_desugared/lib.rs" > "$STAGE/vf1.log" 2>&1; then
  cat "$STAGE/vf1.log"
  echo "ERROR: extend_desugared UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf1.log"
if ! grep -q "No matching heap chunks" "$STAGE/vf1.log"; then
  echo "ERROR: extend_desugared UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_extend_desugared/lib.rs" > "$STAGE/rc1.log" 2>&1; then
  cat "$STAGE/rc1.log"
  echo "ERROR: extend_desugared UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc1.log"

# ---- Negative Test 2: 1-line OOB UB mutant in default SpecExtendWith::spec_extend_with ----
cp -a "$STAGE/verified_base" "$STAGE/mut_spec_extend_with"
python3 - "$STAGE/mut_spec_extend_with/vec/spec_extend_with.rs" << 'PY'
import sys
p = sys.argv[1]
txt = open(p).read()
old = "ptr = unsafe { ptr.add(1) };"
new = "ptr = unsafe { ptr.add(2) };"
assert txt.count(old) == 1
open(p, "w").write(txt.replace(old, new, 1))
PY

if verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/mut_spec_extend_with/lib.rs" > "$STAGE/vf2.log" 2>&1; then
  cat "$STAGE/vf2.log"
  echo "ERROR: spec_extend_with UB mutant unexpectedly PASSED VeriFast!"
  exit 1
fi
cat "$STAGE/vf2.log"
if ! grep -qE "Pointer may be out of bounds|No matching heap chunks" "$STAGE/vf2.log"; then
  echo "ERROR: spec_extend_with UB mutant failed VeriFast for an unexpected reason!"
  exit 1
fi
if refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/mut_spec_extend_with/lib.rs" > "$STAGE/rc2.log" 2>&1; then
  cat "$STAGE/rc2.log"
  echo "ERROR: spec_extend_with UB mutant unexpectedly PASSED refinement-checker!"
  exit 1
fi
cat "$STAGE/rc2.log"

for pair in "vec_mod.rs:vec/mod.rs" "spec_extend_with.rs:vec/spec_extend_with.rs" "set_len_on_drop.rs:vec/set_len_on_drop.rs"; do
  orig="${pair%%:*}"
  src="${pair##*:}"
  if ! diff "../mod.rs/original/$orig" "$ALLOC_SRC/$src"; then
    echo "::error title=VeriFast negative proof out of date::original/$orig differs from library/alloc/src/$src"
    false
  fi
done
