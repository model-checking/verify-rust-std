#!/bin/bash
# Verify all Challenge 10 String memory-safety harnesses with the patched toolchain.
set -euo pipefail

tool_dir="$(cd "$(dirname "$0")" && pwd)"
repo_root="$(cd "$tool_dir/../.." && pwd)"
installation="$("$tool_dir/build-tools.sh")"

export PATH="$installation/cbmc/bin:$PATH"
export RUSTFLAGS="--cfg ch10_proofs"

harnesses=(
  string::verify_ch10::check_pop
  string::verify_ch10::check_remove
  string::verify_ch10::check_insert
  string::verify_ch10::check_drain_drop
  string::verify_ch10::check_drain_next
  string::verify_ch10::check_into_boxed_str
  string::verify_ch10::check_leak
  string::verify_ch10::check_insert_str_unbounded
  string::verify_ch10::check_split_off_unbounded
  string::verify_ch10::check_retain_empty_unbounded
  string::verify_ch10::check_retain_unbounded
  string::verify_ch10::check_replace_range_unbounded
  string::verify_ch10::check_remove_matches_empty_unbounded
  string::verify_ch10::check_remove_matches_unbounded
  string::verify_ch10::verify_chars_next_contract
  string::verify_ch10::verify_encode_utf8_raw_unchecked_contract
  string::verify_ch10::verify_from_utf16_contract_unbounded
  string::verify_ch10::check_from_utf16le_unbounded
  string::verify_ch10::check_from_utf16be_unbounded
  string::verify_ch10::verify_from_utf16_lossy_contract_unbounded
  string::verify_ch10::check_from_utf16le_lossy_unbounded
  string::verify_ch10::check_from_utf16be_lossy_unbounded
  vec::splice::verify_splice::verify_drain_fill_bytes_contract
  vec::splice::verify_splice::verify_drain_fill_into_iter_contract
  vec::splice::verify_splice::verify_drain_move_tail_contract
  vec::splice::verify_splice::verify_raw_vec_reserve_noop_contract
  vec::splice::verify_splice::verify_splice_drop_bytes_contract
)
harness_args=()
for harness in "${harnesses[@]}"; do
  harness_args+=(--harness "$harness")
done

"$installation/kani/scripts/kani" verify-std -Z unstable-options "$repo_root/library" \
  --target-dir "$repo_root/library/target/ch10" \
  -Z function-contracts -Z mem-predicates -Z float-lib -Z c-ffi -Z loop-contracts \
  -Z quantifiers -Z stubbing \
  --no-assert-contracts --no-assertion-reach-checks --exact \
  "${harness_args[@]}" \
  --jobs "${CH10_JOBS:-2}" --output-format=terse \
  --cbmc-args --object-bits 10
