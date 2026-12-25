set -e

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet called from
# check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
#
# The proof is for aarch64 without NEON. On another host, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the toolchain of that VeriFast.
# VeriFast on the whole crate takes about 25 minutes.

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# original/num/imp/ holds the library's files, unchanged.
LIB=../../../../library/core/src/num/imp
for f in bignum.rs diy_float.rs fmt.rs traits.rs flt2dec/mod.rs flt2dec/decoder.rs flt2dec/estimator.rs \
         flt2dec/strategy/dragon.rs flt2dec/strategy/grisu.rs; do
  diff original/num/imp/$f $LIB/$f || stop "original/num/imp/$f differs from library/core/src/num/imp/$f."
done
echo "ok: the nine files of original/num/imp/ are those of library/core/src/num/imp/"

# The functions that are NOT verified: VeriFast checks every call to them against the contract it generates from their
# signature (README.md, "What is assumed").
TRUST=()
while IFS= read -r FN; do [ -n "$FN" ] && TRUST+=(-trust_fn "$FN"); done < trusted_fns.txt
[ "${#TRUST[@]}" = 2 ] || stop "trusted_fns.txt should name 1 function."

ARGS="--edition 2024 -C target-feature=-neon -C overflow-checks=off${VFTARGET:+ --target $VFTARGET}"

# VeriFast, with debug assertions off (README.md says why only off).
OUT=$TMP/verifast
verifast -verbose 1 -rustc_args "$ARGS -C debug-assertions=off" -skip_specless_fns -ignore_unwind_paths \
  -wrapping_arithmetic -track_raw_ref_mut -allow_dead_code "${TRUST[@]}" verified/lib.rs > "$OUT" 2>&1 \
  || { tail -n 20 "$OUT"; stop "VeriFast refuses the proof."; }
grep '^0 errors found' "$OUT" || stop "VeriFast did not report 0 errors."
grep -qE '(^|[^0-9])1 functions? NOT VERIFIED \(-trust_fn\)' "$OUT" || stop "VeriFast did not report the 1 trusted function."
# `*x >= *y` on the big numbers is the default `PartialOrd::ge`, whose contract (lib.rsspec) holds because it calls only the
# type's own `partial_cmp`. So that `partial_cmp` must be verified, not skipped for want of a contract.
if grep -E 'skipped \(no explicit spec' "$OUT" | grep -qF 'PartialOrd>::partial_cmp'; then stop "A partial_cmp of the big numbers is skipped."; fi
grep -qF "Verifying function 'num::imp::bignum::<num::imp::bignum::Big64x20 as core::cmp::PartialOrd>::partial_cmp'" "$OUT" \
  || stop "Not verified: Big64x20's partial_cmp"
# Dragon's `is_zero__VeriFast_wrapper` calls `Big64x20::is_zero`, which calls `digits` and passes a closure to `all`. Each must be
# verified, the closure's body too, not skipped for want of a contract. The same for `round_up`, which passes a closure to
# `rposition__VeriFast_wrapper`.
for FN in 'num::imp::flt2dec::strategy::dragon::is_zero__VeriFast_wrapper' 'num::imp::bignum::Big64x20::is_zero' \
          'num::imp::bignum::Big64x20::is_zero::{closure#0}' 'num::imp::bignum::Big64x20::digits' \
          'num::imp::flt2dec::round_up' 'num::imp::flt2dec::round_up::{closure#0}' 'num::imp::flt2dec::rposition__VeriFast_wrapper'; do
  grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified: $FN"
done
# Dragon's mul_pow10 (through its wrapper) is verified, with what it calls; none of them may be skipped for want of a contract.
for FN in strategy::dragon::mul_pow10__VeriFast_wrapper strategy::dragon::mul_pow10; do
  grep -qF "Verifying function 'num::imp::flt2dec::$FN'" "$OUT" || stop "Not verified: $FN"
done
for FN in Big64x20::mul_digits Big64x20::mul_digits::mul_inner Big64x20::digits '<u64 as num::imp::bignum::FullOps>::full_mul_add'; do
  grep -qF "Verifying function 'num::imp::bignum::$FN'" "$OUT" || stop "Not verified: $FN"
done
# The float trait fns that decode calls have contracts (traits.rs, decoder.rs), and every impl of them is checked against these.
# A specless impl would be skipped, so each impl for f16, f32 and f64 has to be verified, and none may be listed as skipped.
if grep -E 'skipped \(no explicit spec' "$OUT" | grep -qE 'as num::imp::(traits::Float>::(to_bits|classify)|flt2dec::decoder::DecodableFloat>::min_pos_norm_value)'; then
  stop "An impl of Float::to_bits, Float::classify or DecodableFloat::min_pos_norm_value is skipped."
fi
for TY in f16 f32 f64; do
  for FN in "traits::<$TY as num::imp::traits::Float>::to_bits" "traits::<$TY as num::imp::traits::Float>::classify" \
            "flt2dec::decoder::<$TY as num::imp::flt2dec::decoder::DecodableFloat>::min_pos_norm_value"; do
    grep -qF "Verifying function 'num::imp::$FN'" "$OUT" || stop "Not verified: $FN"
  done
done
# decode is verified (not trusted, not skipped), and so is what it calls: the default body of FloatExt::integer_decode, the three
# impls of CastInto::cast, and the wrappers of integer_decode's operations (inlined by the refinement checker).
if grep -E 'skipped \(no explicit spec' "$OUT" | grep -qE 'decoder::decode|FloatExt::integer_decode|CastInto<i16>>::cast|traits::(shr|shl|and|or_shl|int_eq)__VeriFast_wrapper'; then
  stop "decode, integer_decode, a cast impl or a wrapper of integer_decode is skipped."
fi
for FN in flt2dec::decoder::decode traits::FloatExt::integer_decode "traits::<u16 as num::imp::traits::CastInto<i16>>::cast" \
          "traits::<u32 as num::imp::traits::CastInto<i16>>::cast" "traits::<u64 as num::imp::traits::CastInto<i16>>::cast" \
          traits::shr__VeriFast_wrapper traits::shl__VeriFast_wrapper traits::and__VeriFast_wrapper traits::or_shl__VeriFast_wrapper \
          traits::int_eq__VeriFast_wrapper; do
  grep -qF "Verifying function 'num::imp::$FN'" "$OUT" || stop "Not verified: $FN"
  if grep -qxF "num::imp::$FN" trusted_fns.txt; then stop "Trusted: $FN"; fi
done

# -skip_specless_fns skips a function without a contract. So each of the 12 functions of the challenge has to be among
# the functions that VeriFast says it verifies.
N=0
while IFS= read -r FN; do
  grep -qF "Verifying function 'num::imp::flt2dec::$FN'" "$OUT" || stop "Not verified: $FN"
  if grep -qxF "num::imp::flt2dec::$FN" trusted_fns.txt; then stop "A function of the challenge is trusted: $FN"; fi
  N=$((N + 1))
done <<'EOF'
digits_to_dec_str
digits_to_exp_str
to_shortest_str
to_shortest_exp_str
to_exact_exp_str
to_exact_fixed_str
strategy::grisu::format_shortest_opt
strategy::grisu::format_shortest
strategy::grisu::format_exact_opt
strategy::grisu::format_exact
strategy::dragon::format_shortest
strategy::dragon::format_exact
EOF
[ "$N" = 12 ] || stop "The list of functions has $N names instead of 12."
echo "ok: all 12 functions of the challenge are verified"

# Second run: the functions named in panic_fns.txt (one full name per line, as VeriFast prints it after "Verifying function"),
# also on the paths after a panic: without -ignore_unwind_paths, one function at a time (-focus), because the other functions
# don't pass this run yet. -wrapping_arithmetic is allowed without -ignore_unwind_paths only because the last
# `-C overflow-checks` setting in $ARGS is `-C overflow-checks=off`: in such a build + - * << >> and negation wrap and never panic, so the MIR that VeriFast checks has
# every unwind edge of the build (README.md, assumption 3). VeriFast says so in its success message, which is checked below.
# The same trusted helper (trusted_fns.txt). If panic_fns.txt is empty, this run is skipped.
panic_run() { # FILE LINE NAME
  verifast -verbose 1 -rustc_args "$ARGS -C debug-assertions=off" -skip_specless_fns -wrapping_arithmetic -track_raw_ref_mut \
    -allow_dead_code "${TRUST[@]}" -focus "$1:$2" verified/lib.rs > "$TMP/one" 2>&1 \
    || { tail -n 20 "$TMP/one"; stop "VeriFast refuses $3 with the paths after a panic."; }
  grep -q '^0 errors found' "$TMP/one" || stop "VeriFast did not report 0 errors for $3 with the paths after a panic."
  grep -qF 'with the paths after a panic checked: overflow of + - * << >> and negation is allowed, not excluded; ONLY for builds without overflow checks' "$TMP/one" \
    || stop "VeriFast did not report the run with the paths after a panic checked, for builds without overflow checks ($3)."
  grep -qE '(^|[^0-9])1 functions? NOT VERIFIED \(-trust_fn\)' "$TMP/one" || stop "VeriFast did not report the 1 trusted function ($3)."
  grep -qF "Verifying function '$3'" "$TMP/one" || stop "Not verified with the paths after a panic: $3"
}
P=0
while IFS= read -r FN; do
  [ -n "$FN" ] || continue
  if grep -qxF "$FN" trusted_fns.txt; then stop "A function in panic_fns.txt is trusted: $FN"; fi
  LOC=$(grep -F "Verifying function '$FN'" "$OUT" | head -n 1 | sed -n 's/.*\(verified\/[^(]*\)(\([0-9]*\),.*/\1 \2/p')
  [ -n "$LOC" ] || stop "Not verified in the first run, so no line for: $FN"
  panic_run $LOC "$FN"
  P=$((P + 1))
done < panic_fns.txt
if [ "$P" = 0 ]; then
  echo "skipped: panic_fns.txt is empty, so no function is verified with the paths after a panic"
else
  echo "ok: $P functions are verified also on the paths after a panic (panic_fns.txt)"
fi

# Refinement in two steps, with debug assertions on and off. original-directives/ is original/ with six `/*@~mut@*/`
# directives (README.md); the first step checks that they change nothing.
for DEBUG in on off; do
  RUSTC_ARGS="$ARGS -C debug-assertions=$DEBUG"
  refinement-checker --rustc-args "$RUSTC_ARGS" --ignore-directives original/lib.rs original-directives/lib.rs > "$TMP/rc1" 2>&1 \
    || { tail -n 20 "$TMP/rc1"; stop "original-directives/ does not refine original/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/rc1" || stop "Step 1: the refinement checker did not report success (debug assertions $DEBUG)."
  refinement-checker --rustc-args "$RUSTC_ARGS" original-directives/lib.rs verified/lib.rs > "$TMP/rc2" 2>&1 \
    || { tail -n 20 "$TMP/rc2"; stop "verified/ does not refine original-directives/ (debug assertions $DEBUG)."; }
  grep '^No refinement errors found' "$TMP/rc2" || stop "Step 2: the refinement checker did not report success (debug assertions $DEBUG)."
done

if grep -rnE '(^|[^_[:alnum:]])assume\(|assume_correct' verified; then stop "An assume statement or an assumed function."; fi
echo "ok: no assume statement and no assumed function body"
echo "ALL CHECKS PASSED"
