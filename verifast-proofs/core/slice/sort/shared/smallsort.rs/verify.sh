set -e -x

export VFVERSION=26.10

verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -extern_spec std=std_extra.rsspec verified/lib.rs
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume -extern_spec std=std_extra.rsspec verified-defaults/lib.rs
refinement-checker --rustc-args "--edition 2024" rewritten/lib.rs verified/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" rewritten/lib.rs verified-defaults/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" --ignore-directives original/lib.rs with-directives/lib.rs > /dev/null
diff with-directives/lib.rs rewritten/lib.rs
diff verified/lib.rs verified-defaults/lib.rs
diff -u <(sed -n '/=== SHARED_SPEC_BEGIN ===/,/=== SHARED_SPEC_END ===/p' verified/smallsort.rs) <(sed -n '/=== SHARED_SPEC_BEGIN ===/,/=== SHARED_SPEC_END ===/p' verified-defaults/smallsort.rs)
test -n "$(sed -n '/=== SHARED_SPEC_BEGIN ===/,/=== SHARED_SPEC_END ===/p' verified/smallsort.rs)"
diff -u <(sed -n '/=== CALLEE_SPEC_BEGIN: small_sort_general ===/,/=== CALLEE_SPEC_END: small_sort_general ===/p' verified/smallsort.rs) <(sed -n '/=== CALLEE_SPEC_BEGIN: small_sort_general ===/,/=== CALLEE_SPEC_END: small_sort_general ===/p' verified-defaults/smallsort.rs)
test -n "$(sed -n '/=== CALLEE_SPEC_BEGIN: small_sort_general ===/,/=== CALLEE_SPEC_END: small_sort_general ===/p' verified/smallsort.rs)"
diff -u <(sed -n '/=== CALLEE_SPEC_BEGIN: insertion_sort_shift_left ===/,/=== CALLEE_SPEC_END: insertion_sort_shift_left ===/p' verified/smallsort.rs) <(sed -n '/=== CALLEE_SPEC_BEGIN: insertion_sort_shift_left ===/,/=== CALLEE_SPEC_END: insertion_sort_shift_left ===/p' verified-defaults/smallsort.rs)
test -n "$(sed -n '/=== CALLEE_SPEC_BEGIN: insertion_sort_shift_left ===/,/=== CALLEE_SPEC_END: insertion_sort_shift_left ===/p' verified/smallsort.rs)"
diff -u with-directives/smallsort.rs rewritten/smallsort.rs | tail -n +3 | diff -u insert_tail_drop.diff -
if ! diff original/smallsort.rs ../../../../../../library/core/src/slice/sort/shared/smallsort.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
