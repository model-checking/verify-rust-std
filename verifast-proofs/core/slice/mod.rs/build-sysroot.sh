#!/usr/bin/env bash
# Build cached Rust sysroot artifacts needed to verify core::slice standalone
# with zero modifications to library/ or original/slice/{mod,raw,rotate}.rs.
#
# libcore_noslice.rlib is built from the rust-src component of the pinned toolchain, not from this repository's
# library/core, and from an edited copy of it (see the Python block below): two attributes are removed from
# slice/mod.rs and three from slice/raw.rs, the inherent methods of core's own slice impls become pub(crate), and
# ptr::align_offset, the pub(crate) functions among five named ub_checks functions, and the start and end fields
# of ops::RangeInclusive become public. Despite its name the rlib still contains core's own slice module. Every
# core item that the proof calls outside slice/{mod,raw,rotate}.rs is therefore the toolchain's version, trusted
# through its contract.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_slice_mod}"
LIB_DIR="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"

if [ -f "$LIB_DIR/libcore_noslice.rlib" ] && [ -f "$LIB_DIR/libsafety.so" ]; then
  echo "Sysroot already built at $LIB_DIR"
  exit 0
fi

RUST_SYSROOT="$("$RUSTC" --print sysroot)"
RUST_SRC="$RUST_SYSROOT/lib/rustlib/src/rust/library"
if [ ! -d "$RUST_SRC/core" ]; then
  echo "Installing rust-src component for $TOOLCHAIN..."
  rustup component add --toolchain "$TOOLCHAIN" rust-src
fi

mkdir -p "$LIB_DIR"
cp -rn "$RUST_SYSROOT/lib/rustlib/$HOST_TRIPLE/lib/"* "$LIB_DIR/" 2>/dev/null || true

TMPWORK="$(mktemp -d)"
trap 'rm -rf "$TMPWORK"' EXIT

echo "Building libsafety.so..."
"$RUSTC" --edition=2024 --crate-type=proc-macro --crate-name safety \
  "$SCRIPT_DIR/original/safety.rs" \
  -o "$LIB_DIR/libsafety.so"

echo "Building libcore_noslice.rlib from $RUST_SRC/core..."
cp -r "$RUST_SRC/core" "$TMPWORK/core"
ln -s "$RUST_SRC/stdarch" "$TMPWORK/stdarch"
ln -s "$RUST_SRC/portable-simd" "$TMPWORK/portable-simd"

python3 - "$TMPWORK/core/src" <<'PY'
import os, re, sys

src = sys.argv[1]

# 1. slice/mod.rs: strip duplicate lang/diagnostic items and demote inherent
#    impl methods on slice types to pub(crate) to prevent E0034 method ambiguity.
p = os.path.join(src, "slice", "mod.rs")
s = open(p).read()
for needle in [
    '    #[lang = "slice_len_fn"]\n',
    '    #[rustc_diagnostic_item = "slice_iter"]\n',
]:
    assert s.count(needle) == 1, f"Missing {needle!r}"
    s = s.replace(needle, "", 1)

lines = s.splitlines(True)
out = []
in_inherent = False
brace_depth = 0
inherent_re = re.compile(r"^impl(?:<[^>]*>)?\s+\[")
fn_re = re.compile(r"^(\s*)pub\s+((?:const\s+)?(?:unsafe\s+)?fn\s+)")
for line in lines:
    if not in_inherent and inherent_re.match(line):
        in_inherent = True
        brace_depth = 0
    if in_inherent:
        if brace_depth == 1:
            line = fn_re.sub(r"\1pub(crate) \2", line)
        brace_depth += line.count("{") - line.count("}")
        if brace_depth <= 0 and "{" not in line and "}" in line:
            in_inherent = False
    out.append(line)
open(p, "w").write("".join(out))

# 2. slice/raw.rs: strip duplicate diagnostic items
p_raw = os.path.join(src, "slice", "raw.rs")
sr = open(p_raw).read()
for needle in [
    '#[rustc_diagnostic_item = "slice_from_raw_parts"]\n',
    '#[rustc_diagnostic_item = "slice_from_raw_parts_mut"]\n',
    '#[rustc_diagnostic_item = "slice_from_ref"]\n',
]:
    assert sr.count(needle) == 1, f"Missing {needle!r}"
    sr = sr.replace(needle, "", 1)
open(p_raw, "w").write(sr)

# 3. ptr/mod.rs: expose align_offset (unstable) so slice/mod.rs can call crate::ptr::align_offset
p_ptr = os.path.join(src, "ptr", "mod.rs")
sp = open(p_ptr).read()
old = "pub(crate) unsafe fn align_offset"
assert sp.count(old) == 1
sp = sp.replace(old, '#[unstable(feature = "core_intrinsics", issue = "none")]\npub unsafe fn align_offset', 1)
open(p_ptr, "w").write(sp)

# 4. ub_checks.rs: expose check_language_ub, maybe_is_aligned_and_not_null, is_valid_allocation_size
p_ub = os.path.join(src, "ub_checks.rs")
sub = open(p_ub).read()
for fn in ["check_language_ub", "maybe_is_aligned_and_not_null", "maybe_is_aligned", "is_valid_allocation_size", "maybe_is_nonoverlapping"]:
    old = f"pub(crate) const fn {fn}"
    if old in sub:
        sub = sub.replace(old, f'#[unstable(feature = "ub_checks", issue = "none")]\n#[rustc_const_stable_indirect]\npub const fn {fn}', 1)
open(p_ub, "w").write(sub)

# 4b. ops/range.rs: expose RangeInclusive::{start,end} used by GetDisjointMutIndex
p_rng = os.path.join(src, "ops", "range.rs")
srng = open(p_rng).read()
srng = srng.replace("    pub(crate) start: Idx,\n    pub(crate) end: Idx,",
                    '    #[unstable(feature = "range_inclusive_fields", issue = "none")]\n    pub start: Idx,\n    #[unstable(feature = "range_inclusive_fields", issue = "none")]\n    pub end: Idx,', 1)
open(p_rng, "w").write(srng)

# slice/iter.rs is not edited: the rlib keeps core's own slice iterators.
PY

"$RUSTC" --crate-name core --crate-type lib --edition=2024 \
  "$TMPWORK/core/src/lib.rs" \
  -C opt-level=0 -C debuginfo=0 \
  -Z force-unstable-if-unmarked \
  --remap-path-prefix "$TMPWORK/core=$RUST_SRC/core" \
  -A warnings \
  -o "$LIB_DIR/libcore_noslice.rlib"

echo "Successfully built Ch17 sysroot at $LIB_DIR"
