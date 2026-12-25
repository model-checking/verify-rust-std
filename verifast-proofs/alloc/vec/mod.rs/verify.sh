set -e -x

export VFVERSION=26.10

# Ensure VeriFast toolchain is available; also ensure pinned rustc (nightly-2026-09-25)
# is installed even when $VERIFAST_HOME was restored from a cache.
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
  -o "$STAGE/libsafety.$SO_EXT" safety_stub.rs

ALLOC_SRC="../../../../library/alloc/src"
VF_ORIG="$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original"

stage_tree() {
  local dst="$1"
  mkdir -p "$dst/boxed" "$dst/collections/vec_deque" "$dst/raw_vec" "$dst/vec"
  cp lib.rs "$dst/lib.rs"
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
cp original/vec_mod.rs "$STAGE/original/vec/mod.rs"
cp original/spec_extend_with.rs "$STAGE/original/vec/spec_extend_with.rs"
cp original/set_len_on_drop.rs "$STAGE/original/vec/set_len_on_drop.rs"

cp -a "$STAGE/original" "$STAGE/with-directives"
cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STAGE/with-directives/raw_vec/mod.rs"
cp with-directives/spec_extend_with.rs "$STAGE/with-directives/vec/spec_extend_with.rs"

cp -a "$STAGE/with-directives" "$STAGE/verified"
cp verified/raw_vec_mod.rs "$STAGE/verified/raw_vec/mod.rs"
cp verified/vec_mod.rs "$STAGE/verified/vec/mod.rs"
cp verified/spec_extend_with.rs "$STAGE/verified/vec/spec_extend_with.rs"
cp verified/set_len_on_drop.rs "$STAGE/verified/vec/set_len_on_drop.rs"

RUSTC_ARGS="--crate-name alloc --edition 2024 --extern safety=$STAGE/libsafety.$SO_EXT"

# Run VeriFast and enforce that verification succeeds with `0 errors found` AND
# at least `min_stmts` statements verified (preventing silent passes on 0 statements).
LAST_VF_STMTS=0
run_vf_checked() {
  local label="$1"
  local min_stmts="$2"
  shift 2
  local log="$STAGE/vf_${label}.log"
  verifast "$@" > "$log" 2>&1
  cat "$log"
  LAST_VF_STMTS="$(python3 - "$log" "$label" "$min_stmts" << 'PY'
import re, sys
txt = open(sys.argv[1]).read()
label, min_stmts = sys.argv[2], int(sys.argv[3])
m = re.search(r"0 errors found \((\d+) statements verified\)", txt)
assert m, f"[{label}] Missing '0 errors found (<N> statements verified)' line in VeriFast output"
n = int(m.group(1))
assert n >= min_stmts and n > 0, f"[{label}] Verified statement count {n} < required minimum {min_stmts}"
print(n)
PY
)"
  echo "[verify.sh] $label: 0 errors found ($LAST_VF_STMTS statements verified >= $min_stmts)"
}

run_vf_checked "verified" 2000 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified/lib.rs"
STMTS_VERIFIED="$LAST_VF_STMTS"

# Verify the `T: TrivialClone` specialization of `SpecExtendWith::spec_extend_with`
# separately (VeriFast 26.10 maps both Rust specializations to the same symbol name,
# so annotating both in one crate triggers "Duplicate function prototype").
cp -a "$STAGE/verified" "$STAGE/verified_trivial"
cp verified/spec_extend_with_trivial.rs "$STAGE/verified_trivial/vec/spec_extend_with.rs"
run_vf_checked "verified_trivial" 2000 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified_trivial/lib.rs"
STMTS_TRIVIAL="$LAST_VF_STMTS"

# Non-vacuity client proofs: verify that an ordinary safe-Rust caller starting
# from `Vec::new_in(alloc)` (with only `thread_token(currentThread)` and `<A>.own`)
# establishes the exact precondition of ALL 6 verified unified-crate targets:
# `default SpecExtendWith::spec_extend_with`, `TrivialClone SpecExtendWith::spec_extend_with`,
# `Vec::extend_desugared`, `Vec::retain_mut`, `Vec::dedup_by`, and `Vec::dedup_tail`.
cp -a "$STAGE/verified" "$STAGE/client"
cp non_vacuity_client.rs "$STAGE/client/vec/non_vacuity_client.rs"
python3 - "$STAGE/client/vec/mod.rs" "$STAGE/client/vec/spec_extend_with.rs" non_vacuity_client.rs non_vacuity_client_spec_extend_with.rs << 'PY'
import sys
vec_mod, spec_ew, client_rs, client_sew = sys.argv[1:5]
assert "assume(" not in open(client_rs).read(), "non_vacuity_client.rs must contain zero assume() statements"
assert "assume(" not in open(client_sew).read(), "non_vacuity_client_spec_extend_with.rs must contain zero assume() statements"
with open(vec_mod, "a") as f:
    f.write("\nmod non_vacuity_client;\n")
txt = open(spec_ew).read()
marker = "\nimpl<T: TrivialClone, A: Allocator> SpecExtendWith<T> for Vec<T, A> {"
assert marker in txt, "Expected TrivialClone impl in spec_extend_with.rs"
txt = txt[: txt.index(marker)] + "\n" + open(client_sew).read()
open(spec_ew, "w").write(txt)
PY
run_vf_checked "client" "$((STMTS_VERIFIED + 1))" -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/client/lib.rs"

cp -a "$STAGE/verified_trivial" "$STAGE/client_trivial"
python3 - "$STAGE/client_trivial/vec/spec_extend_with.rs" non_vacuity_client_trivial_spec_extend_with.rs << 'PY'
import sys
spec_ew, client_triv = sys.argv[1:3]
assert "assume(" not in open(client_triv).read(), "non_vacuity_client_trivial_spec_extend_with.rs must contain zero assume() statements"
with open(spec_ew, "a") as f:
    f.write("\n" + open(client_triv).read())
PY
run_vf_checked "client_trivial" "$((STMTS_TRIVIAL + 1))" -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/client_trivial/lib.rs"

# Companion zero-`assume` proof of `SetLenOnDrop::{new, increment_len, drop}` (no `-allow_assume`!):
run_vf_checked "set_len_on_drop_proof" 100 -rustc_args "--edition 2024" -ignore_unwind_paths set_len_on_drop_proof.rs
python3 - "$ALLOC_SRC/vec/set_len_on_drop.rs" set_len_on_drop_proof.rs << 'PY'
import re, sys

def strip_comments(code: str) -> str:
    # Remove block comments (including VeriFast /*@ ... @*/) and line comments (including //@)
    code = re.sub(r"/\*.*?\*/", "", code, flags=re.S)
    code = re.sub(r"//[^\n]*", "", code)
    return re.sub(r"\s+", " ", code).strip()

def extract_fn_body(src: str, header_re: str) -> str:
    m = re.search(header_re, src, flags=re.S)
    assert m, f"Could not locate function header matching {header_re!r}"
    # Find opening brace of the function body (skipping ghost blocks /*@ ... @*/ and //@ lines)
    i = m.end()
    n = len(src)
    while i < n:
        if src.startswith("/*", i):
            end = src.find("*/", i + 2)
            assert end != -1
            i = end + 2
        elif src.startswith("//", i):
            end = src.find("\n", i + 2)
            i = n if end == -1 else end + 1
        elif src[i] == "{":
            break
        else:
            i += 1
    assert i < n and src[i] == "{", f"Missing body brace for {header_re!r}"
    depth = 0
    start = i
    while i < n:
        if src.startswith("/*", i):
            end = src.find("*/", i + 2)
            assert end != -1
            i = end + 2
            continue
        if src.startswith("//", i):
            end = src.find("\n", i + 2)
            i = n if end == -1 else end + 1
            continue
        if src[i] == "{":
            depth += 1
        elif src[i] == "}":
            depth -= 1
            if depth == 0:
                return strip_comments(src[start + 1 : i])
        i += 1
    raise AssertionError(f"Unclosed body brace for {header_re!r}")

src = open(sys.argv[1]).read()
prf = open(sys.argv[2]).read()

prod_new = extract_fn_body(src, r"pub\(super\)\s+fn\s+new\s*\([^)]*\)\s*->\s*Self")
prod_inc = extract_fn_body(src, r"pub\(super\)\s+fn\s+increment_len\s*\([^)]*\)")
prod_drop = extract_fn_body(src, r"impl\s+Drop\s+for\s+SetLenOnDrop<'_>\s*\{.*?fn\s+drop\s*\(&mut\s+self\)")

checks = [
    ("new_checked", r"pub\s+unsafe\s+fn\s+new_checked\s*\([^)]*\)\s*->\s*Self", prod_new),
    ("increment_len_checked", r"pub\s+unsafe\s+fn\s+increment_len_checked\s*\([^)]*\)", prod_inc),
    ("increment_len_preserves_bound", r"pub\s+unsafe\s+fn\s+increment_len_preserves_bound\s*\([^)]*\)", prod_inc),
    ("drop_writeback_preserves_fbc", r"pub\s+unsafe\s+fn\s+drop_writeback_preserves_fbc\s*\([^)]*\)", prod_drop),
    ("drop_writeback_exact", r"pub\s+unsafe\s+fn\s+drop_writeback_exact\s*\([^)]*\)", prod_drop),
    ("SetLenOnDropTrait::increment_len", r"impl<'a>\s+SetLenOnDropTrait<'a>\s*\{.*?pub\s+unsafe\s+fn\s+increment_len\s*\([^)]*\)", prod_inc),
    ("SetLenOnDropTrait::drop", r"impl<'a>\s+Drop\s+for\s+SetLenOnDropTrait<'a>\s*\{.*?fn\s+drop\s*\(&mut\s+self\)", f"unsafe {{ {prod_drop} }}"),
]
for name, pat, expected in checks:
    got = extract_fn_body(prf, pat)
    assert got == expected, f"Body mismatch for {name}: got {got!r}, expected {expected!r}"
trait_new = extract_fn_body(prf, r"impl<'a>\s+SetLenOnDropTrait<'a>\s*\{.*?pub\s+unsafe\s+fn\s+new\s*\([^)]*\)\s*->\s*Self")
assert trait_new == "let local_len = *len; let res = SetLenOnDropTrait { local_len, len: len as *mut usize, _marker: PhantomData }; res", f"Unexpected SetLenOnDropTrait::new body: {trait_new!r}"
assert "assume(" not in prf, "set_len_on_drop_proof.rs must contain zero assume() statements"
print(f"set_len_on_drop_proof.rs scoped method-body sync check ({len(checks) + 1}/8 methods, 0 assume): OK")
PY
refinement-checker --ignore-directives --rustc-args "$RUSTC_ARGS" "$STAGE/original/lib.rs" "$STAGE/with-directives/lib.rs" > /dev/null
refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs" > /dev/null
refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified_trivial/lib.rs" > /dev/null

if ! diff original/vec_mod.rs "$ALLOC_SRC/vec/mod.rs"; then
  echo "::error title=VeriFast proof out of date::original/vec_mod.rs differs from library/alloc/src/vec/mod.rs"
  false
fi
if ! diff original/spec_extend_with.rs "$ALLOC_SRC/vec/spec_extend_with.rs"; then
  echo "::error title=VeriFast proof out of date::original/spec_extend_with.rs differs from library/alloc/src/vec/spec_extend_with.rs"
  false
fi
if ! diff original/set_len_on_drop.rs "$ALLOC_SRC/vec/set_len_on_drop.rs"; then
  echo "::error title=VeriFast proof out of date::original/set_len_on_drop.rs differs from library/alloc/src/vec/set_len_on_drop.rs"
  false
fi
python3 sync_raw_vec.py --check

# Trust-boundary invariant check: prevent silent drift in `assume(false)`,
# `//@ assume_correct`, or ghost `assume(...)` counts vs `README.md`.
python3 - << 'PY'
import glob, re

proof_files = [
    "verified/raw_vec_mod.rs",
    "verified/set_len_on_drop.rs",
    "verified/spec_extend_with.rs",
    "verified/spec_extend_with_trivial.rs",
    "verified/vec_mod.rs",
    "set_len_on_drop_proof.rs",
]
client_files = sorted(glob.glob("non_vacuity_client*.rs"))

ac_total = 0
ag_total = 0
for f in proof_files + client_files:
    txt = open(f).read()
    assert "assume(false)" not in txt, f"Forbidden assume(false) found in {f}"
    ac = len(re.findall(r"//@\s*assume_correct\b", txt))
    ag = sum(
        1
        for line in txt.splitlines()
        if "assume(" in line
        and "intrinsics::assume" not in line
        and not line.strip().startswith(("// ", "/* "))
    )
    if f in client_files or f == "set_len_on_drop_proof.rs":
        assert ac == 0 and ag == 0, f"{f} must have 0 assume_correct and 0 ghost assume (got {ac}, {ag})"
    ac_total += ac
    ag_total += ag

assert ac_total == 12, f"Expected 12 local //@ assume_correct directives, found {ac_total}"
assert ag_total == 9, f"Expected 9 local ghost assume(...) statements, found {ag_total}"
print(f"Trust-boundary inventory check ({ac_total} assume_correct, {ag_total} ghost assume, 0 assume(false)): OK")
PY
