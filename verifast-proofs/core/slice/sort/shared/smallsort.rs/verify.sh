set -e -x

export VFVERSION=26.10

check_equal_blocks() {
  local f1="$1" b1="$2" e1="$3" f2="$4" b2="$5" e2="$6" strip2="${7:-}"
  test "$(grep -Fc "$b1" "$f1")" -eq 1
  test "$(grep -Fc "$e1" "$f1")" -eq 1
  test "$(grep -Fc "$b2" "$f2")" -eq 1
  test "$(grep -Fc "$e2" "$f2")" -eq 1
  sed -n "/$b1/,/$e1/{ /$b1/d; /$e1/d; p; }" "$f1" | grep -q .
  sed -n "/$b2/,/$e2/{ /$b2/d; /$e2/d; p; }" "$f2" | grep -q .
  diff -u \
    <(sed -n "/$b1/,/$e1/{ /$b1/d; /$e1/d; p; }" "$f1") \
    <(sed -n "/$b2/,/$e2/{ /$b2/d; /$e2/d; p; }" "$f2" | sed "s/^$strip2//")
}

verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -extern_spec std=std_extra.rsspec verified/lib.rs
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -extern_spec std=std_extra.rsspec verified-defaults/lib.rs
refinement-checker --rustc-args "--edition 2024" rewritten/lib.rs verified/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" rewritten/lib.rs verified-defaults/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" --ignore-directives original/lib.rs with-directives/lib.rs > /dev/null
diff with-directives/lib.rs rewritten/lib.rs
diff verified/lib.rs verified-defaults/lib.rs

# Cross-file spec consistency between `verified/` and `verified-defaults/`
check_equal_blocks \
  verified/smallsort.rs "=== SHARED_SPEC_BEGIN ===" "=== SHARED_SPEC_END ===" \
  verified-defaults/smallsort.rs "=== SHARED_SPEC_BEGIN ===" "=== SHARED_SPEC_END ==="
for callee in usize_checked_mul_48 small_sort_general insertion_sort_shift_left; do
  check_equal_blocks \
    verified/smallsort.rs "=== CALLEE_SPEC_BEGIN: $callee ===" "=== CALLEE_SPEC_END: $callee ===" \
    verified-defaults/smallsort.rs "=== CALLEE_SPEC_BEGIN: $callee ===" "=== CALLEE_SPEC_END: $callee ==="
done

# Freeze-dispatch wrapper contracts must match BOTH verified `UnstableSmallSortFreezeTypeImpl` impls
# (specialized `CopyMarker` impl in `verified/` and default `FreezeMarker` impl in `verified-defaults/`).
for method in THRESHOLD SMALL_SORT; do
  check_equal_blocks \
    verified/smallsort.rs "=== DISPATCH_FREEZE_${method}_SPEC_BEGIN ===" "=== DISPATCH_FREEZE_${method}_SPEC_END ===" \
    verified/smallsort.rs "=== IMPL_FREEZE_${method}_SPEC_BEGIN ===" "=== IMPL_FREEZE_${method}_SPEC_END ===" "    "
  check_equal_blocks \
    verified/smallsort.rs "=== DISPATCH_FREEZE_${method}_SPEC_BEGIN ===" "=== DISPATCH_FREEZE_${method}_SPEC_END ===" \
    verified-defaults/smallsort.rs "=== IMPL_FREEZE_${method}_SPEC_BEGIN ===" "=== IMPL_FREEZE_${method}_SPEC_END ===" "    "
done

# Mechanical trust-base audit: no `assume_correct` or `assume(` outside the documented trusted sections.
TRUST_PAT='(^|[^[:alnum:]_])(assume_correct|assume[[:space:]]*\()'
test "$(grep -Fc "=== TRUSTED_WRAPPERS_BEGIN ===" verified/smallsort.rs)" -eq 1
test "$(grep -Fc "=== TRUSTED_WRAPPERS_END ===" verified/smallsort.rs)" -eq 1
test "$(grep -Fc "=== TRUSTED_FREEZE_DISPATCH_BEGIN ===" verified/smallsort.rs)" -eq 1
test "$(grep -Fc "=== TRUSTED_FREEZE_DISPATCH_END ===" verified/smallsort.rs)" -eq 1
! sed -e '/=== TRUSTED_WRAPPERS_BEGIN ===/,/=== TRUSTED_WRAPPERS_END ===/d' \
      -e '/=== TRUSTED_FREEZE_DISPATCH_BEGIN ===/,/=== TRUSTED_FREEZE_DISPATCH_END ===/d' \
      verified/smallsort.rs | grep -nE "$TRUST_PAT"
test "$(grep -cE '(^|[^[:alnum:]_])assume_correct([^[:alnum:]_]|$)' verified/smallsort.rs)" -eq 23
diff -u <(grep -E '(^|[^[:alnum:]_])assume[[:space:]]*\(' verified/smallsort.rs | sed 's/^[[:space:]]*//') - <<'EOF'
unsafe { intrinsics::assume(b); }
assume(false);
EOF
test "$(grep -cE '(^|[^[:alnum:]_])assume_correct([^[:alnum:]_]|$)' verified/lib.rs)" -eq 2
! grep -nE '(^|[^[:alnum:]_])assume[[:space:]]*\(' verified/lib.rs
# Every `assume_correct` in `verified-defaults/smallsort.rs` must immediately follow a diff-checked `CALLEE_SPEC_END`.
awk '
  /(^|[^[:alnum:]_])assume_correct([^[:alnum:]_]|$)/ {
    if (prev !~ /=== CALLEE_SPEC_END: (usize_checked_mul_48|small_sort_general|insertion_sort_shift_left) ===/) {
      print "Unexpected assume_correct at line " NR ": " $0 > "/dev/stderr"
      exit 1
    }
    count++
  }
  { prev = $0 }
  END { if (count != 3) { print "Expected 3 assume_correct in verified-defaults/smallsort.rs, found " count > "/dev/stderr"; exit 1 } }
' verified-defaults/smallsort.rs
diff -u <(grep -E '(^|[^[:alnum:]_])assume[[:space:]]*\(' verified-defaults/smallsort.rs | sed 's/^[[:space:]]*//') - <<'EOF'
intrinsics::assume(len_div_2 != 0); // This can avoid useless code-gen.
EOF
! grep -nE "$TRUST_PAT" std_extra.rsspec
test "$(grep -cE '^[[:space:]]*lem[[:space:]]+' std_extra.rsspec)" -eq 1
! grep -nE "$TRUST_PAT" non_vacuity_client.rs

# Non-vacuity client: constructively proves `strict_weak_order` and exercises all targets
# in both `ord == none` (UB-freedom) and `ord == some(lt)` (sorting) modes WITHOUT `-allow_assume`.
TMP_CLIENT="$(mktemp -d)"
trap 'rm -rf "$TMP_CLIENT"' EXIT
cp -r verified/* std_extra.rsspec "$TMP_CLIENT/"
mkdir -p "$TMP_CLIENT/smallsort"
cp non_vacuity_client.rs "$TMP_CLIENT/smallsort/non_vacuity_client.rs"
printf '\nmod non_vacuity_client;\n' >> "$TMP_CLIENT/smallsort.rs"
CLIENT_LINES=$(grep -nE '^(lem sorted_take_1|(unsafe )?fn client_)' "$TMP_CLIENT/smallsort/non_vacuity_client.rs" | cut -d: -f1)
test "$(printf '%s\n' "$CLIENT_LINES" | wc -l)" -eq 18
for LINE in $CLIENT_LINES; do
  verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_dead_code -extern_spec std="$TMP_CLIENT/std_extra.rsspec" -focus "$TMP_CLIENT/smallsort/non_vacuity_client.rs:$LINE" "$TMP_CLIENT/lib.rs"
done

diff -u with-directives/smallsort.rs rewritten/smallsort.rs | tail -n +3 | diff -u insert_tail_drop.diff -
if ! diff original/smallsort.rs ../../../../../../library/core/src/slice/sort/shared/smallsort.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
