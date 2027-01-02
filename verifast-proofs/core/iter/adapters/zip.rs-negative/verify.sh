#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/../zip.rs/verify.sh"
zip_setup

# A fresh copy for each mutation keeps a failure tied to a single change.
fresh_empty() {
    label=$1
    case_dir="$zip_tmp/$label"
    mkdir -p "$case_dir/verified"
    crate="$case_dir/verified/lib.rs"
}

fresh() {
    fresh_empty "$1"
    cp "$zip_dir/verified/"{lib.rs,zip.rs,smoke.rs} "$case_dir/verified/"
    source_file="$case_dir/verified/zip.rs"
}

replace_once() {
    local path=$1 before=$2 after=$3
    BEFORE=$before AFTER=$after awk '
        BEGIN { before = ENVIRON["BEFORE"]; after = ENVIRON["AFTER"] }
        (i = index($0, before)) { ++hits; $0 = substr($0, 1, i - 1) after substr($0, i + length(before)) }
        { print }
        END { if (hits != 1) { print "Expected one mutation site, got " hits > "/dev/stderr"; exit 1 } }
    ' "$path" > "$case_dir/changed"
    mv -- "$case_dir/changed" "$path"
}

rejections=0
negative() {
    local diagnostic=$1 context=$2 log="$zip_logs/$label.log" status=0 first
    shift 2
    { printf '%q ' "$@"; printf '\n'; "$@" || status=$?; printf '\nexit=%d\n' "$status"; } > "$log" 2>&1
    first=$(awk '/^ERROR:|^error[:\[]|\([0-9]+,[^)]*\): error: / { print; exit }' "$log")
    if (( status != 1 )) || grep -Eiq 'Fatal error|TODO:|panicked at|error\[E|not yet supported' "$log" ||
        ! grep -Eq -- "$diagnostic" <<< "$first" || ! grep -Fq -- "$context" "$log"; then
        printf 'FAIL %s (exit %s), expected %s and %s in %s\n' "$label" "$status" "$diagnostic" "$context" "$log" >&2
        grep -m3 -E 'error:|ERROR:|Fatal error|panicked at|0 errors found|No refinement errors' "$log" >&2 || :
        return 1
    fi
    ((rejections+=1))
    printf 'PASS %s  %.380s\n' "$label" "$first"
}

vf_reject() {
    negative "$1" "$2" "$zip_tools/bin/verifast" "${zip_opts[@]}" -ignore_unwind_paths -rustc_args "$zip_rust_args -C debug-assertions=on${3:+ $3}" "$crate"
}

rc_reject() {
    negative "$1" "$2" "$zip_tools/bin/refinement-checker" --verbose 1 --rustc-args "$zip_rust_args -C debug-assertions=on${4:+ $4}" "${3:-$zip_dir/original/lib.rs}" "$crate"
}

unwrap_error="error: Cannot prove that 'std::option::Option::None' is not an instance of constructor 'Option::None'"
fold_body="Verifying function 'iter::adapters::zip::$zip_fold'"
for side in left right; do
    if [[ $side == left ]]; then fresh M1; ty=A; else fresh M2; ty=B; fi
    field=${ty,,}
    replace_once "$source_file" "let $side = self.$field.next();" "let $side = Option::<$ty::Item>::None;"
    replace_once "$source_file" "//@ open std::option::Option_own::< <$ty as iter::Iterator>::Item>(t, $side);" ""
    vf_reject "$unwrap_error" "$fold_body"
    zip_require "$zip_logs/$label.log" "$side.unwrap_unchecked()"
done

for ty in A B; do
    if [[ $ty == A ]]; then fresh M3; field=a; side=left; else fresh M4; field=b; side=right; fi
    line="let $side = self.$field.next();"
    replace_once "$source_file" "$line" "let skipped = self.$field.next();
                        core::mem::forget(skipped);
                        //@ assert *(&(*base).$field) |-> ?advanced;
                        //@ close iter::iterator_state::<$ty>(t, advanced, some(avail_$field - 1));
                        $line"
    vf_reject 'error: Cannot prove condition\. \(Cannot prove .*get_std::ops::Range_start.* <= \(n[0-9]+ - 1\)\.' "$fold_body"
    grep -m1 -A1 ': error:' "$zip_logs/$label.log" | grep -Fq "upper - r.start <= avail_$field"
done

for field in a b; do
    if [[ $field == a ]]; then fresh M5; else fresh M6; fi
    replace_once "$source_file" "upper - r.start <= avail_$field &*& " ''
    upper_ty=${field^^}
    vf_reject "error: No matching heap chunks: iter::Budget<$upper_ty>\(t, j[0-9]*, _\)" "$fold_body"
done

fresh M7
replace_once "$source_file" '(upper, false)' '(if upper == 0 { 1 } else { upper }, false)'
vf_reject 'error: Cannot prove condition\. \(Cannot prove \(1 - get_std::ops::Range_start.* <= iter::budget_of\(ah\)' "$fold_body"

fresh M8-batch
replace_once "$source_file" 'if let Some(upper) = hint.1 {' 'if let Some(upper) = None::<usize> {'
vf_reject 'error: Cannot prove condition\. \(Cannot prove \([0-9]{10,} - get_std::ops::Range_start.* <= iter::budget_of\(ah\)' "$fold_body"

fresh M8-size_hint
replace_once "$source_file" '(Some(x), Some(y)) => Some(cmp::min(x, y)),' '(Some(x), Some(_y)) => Some(x),'
vf_reject 'error: Cannot prove condition\. \(Cannot prove get_std_tuple_2__1.* = opt_min\(' "Verifying function 'iter::adapters::zip::$zip_hint'"

fresh M9
replace_once "$source_file" '(upper, false)' '(upper, true)'
rc_reject "^ERROR: The values of the 0'th operand .* are not equal: ScalarInt BoolValue false versus ScalarInt BoolValue true" "Checking function body ${zip_fold}__1"

fresh M10
replace_once "$source_file" 'let hint = (lower, upper);' 'let hint = (a_lower, upper);'
rc_reject '^ERROR: .*ZipImpl<A, B>>::size_hint, .*the return values .* are not equal' "Checking function body $zip_hint"

# Both artifacts use the same crate name, module, trait, item name and source.
# Only rustc's stable defining-crate identity differs.
cat > "$zip_tmp/assoc.rs" <<'RS'
#![no_std]
pub mod iter { pub trait Source { type Item; } }
RS
for alias in left right; do
    zip_run "$zip_logs/M11-build-$alias.log" rustc --edition=2021 --crate-name same --crate-type=rlib -C "metadata=$alias" "$zip_tmp/assoc.rs" -o "$zip_tmp/lib$alias.rlib"
done
alias_args="--extern left=libleft.rlib --extern right=libright.rlib"
for variant in input projection; do
    fresh_empty "M11-$variant"
    mkdir "$case_dir/original"
    input="$case_dir/original/lib.rs"
    if [[ $variant == input ]]; then
        printf '%s\n' '#![no_std]' 'pub fn check<T: left::iter::Source + right::iter::Source>(_: <T as left::iter::Source>::Item) {}' > "$input"
        sed 's/as left::/as right::/' "$input" > "$crate"
        diagnostic='^ERROR: The two functions have different input types: .*ProjectionAlias'
    else
        printf '%s\n' '#![no_std]' 'pub fn check<T: left::iter::Source<Item = usize> + right::iter::Source>() {}' > "$input"
        sed 's/Source<Item = usize> + right::iter::Source/Source + right::iter::Source<Item = usize>/' "$input" > "$crate"
        diagnostic='^ERROR: The two projection clauses have different DefPathHash'
    fi
    rc_reject "$diagnostic" 'Checking function body check' "$input" "$alias_args"
done

fresh M12
cat >> "$source_file" <<'RS'
/*@
lem inconsistent_zip_specs()
    req true;
    ens false;
{}
@*/
RS
vf_reject 'error: (Cannot prove condition\. \(Cannot prove false|Assertion might not hold)' "Verifying function 'inconsistent_zip_specs'"

fresh M12-erased
cat >> "$source_file" <<'RS'
trait WrappedMarker {}
impl WrappedMarker for core::mem::ManuallyDrop<usize> {}
unsafe fn erased_identity_probe(_value: usize)
//@ req true;
//@ ens true;
{
    //@ assert rustc_has_local_trait::<usize>("iter::adapters::zip::WrappedMarker") == false;
}
RS
vf_reject 'error: (Assertion might not hold|Cannot prove condition).*rustc_has_local_trait' 'rustc_has_local_trait::<usize>("iter::adapters::zip::WrappedMarker") == false'

fresh M12-erased-pos
cat >> "$source_file" <<'RS'
trait WrappedMarker {}
impl WrappedMarker for core::mem::ManuallyDrop<usize> {}
unsafe fn witness_wrapped<T: WrappedMarker>()
//@ req true;
//@ ens rustc_has_local_trait::<T>("iter::adapters::zip::WrappedMarker") == true;
{}
unsafe fn forge_wrapped()
//@ req true;
//@ ens rustc_has_local_trait::<usize>("iter::adapters::zip::WrappedMarker") == true;
{
    witness_wrapped::<core::mem::ManuallyDrop<usize>>();
}
RS
vf_reject 'error: Cannot prove condition\. \(Cannot prove rustc_has_local_trait\(T_typeid,' "Verifying function 'iter::adapters::zip::witness_wrapped'"

fresh M12-tuple
cat >> "$crate" <<'RS'
#[allow(non_camel_case_types)]
struct std_tuple_5_<A, B, C, D, E>(A, B, C, D, E);
trait TupleMarker {}
impl TupleMarker for std_tuple_5_<u8, u8, u8, u8, u8> {}
unsafe fn tuple_witness<T: TupleMarker>()
//@ req true;
//@ ens rustc_has_local_trait::<T>("TupleMarker") == true;
{}
unsafe fn tuple_derive_false(_b: (u8, u8, u8, u8, u8))
//@ req true;
//@ ens false;
{
    tuple_witness::<std_tuple_5_<u8, u8, u8, u8, u8>>();
}
RS
vf_reject 'error: Cannot prove condition\. \(Cannot prove rustc_has_local_trait\(T_typeid,' "Verifying function 'tuple_witness'"

printf '%s\n' '#![no_std]' 'pub mod iter { pub unsafe trait TrustedLen {} }' > "$zip_tmp/outside.rs"
zip_run "$zip_logs/M13-build-outside.log" rustc --edition=2021 --crate-type=rlib "$zip_tmp/outside.rs" -o "$zip_tmp/liboutside.rlib"
for variant in iterator foreign; do
    fresh "M13-$variant"
    bound='Iterator'
    if [[ $variant == foreign ]]; then bound+=' + outside::iter::TrustedLen'; fi
    cat >> "$source_file" <<RS
unsafe fn mint_without_local_bound<I: $bound>(p: *mut I)
/*@
req thread_token(?t) &*& atomic_mask(?mask) &*& mask_le(Nlft, mask) == true &*&
    [_]lifetime_dead_token(?k) &*& borrow_end_token(k, iter::hint_end_content::<I>(k, t, p)) &*&
    iter::hint_witness::<I>(k, t, ref_origin(p), ?lo, ?hi);
@*/
/*@
ens thread_token(t) &*& atomic_mask(mask) &*& *p |-> ?i &*& iter::Budget::<I>(t, i, iter::budget_of(hi));
@*/
{
    //@ iter::end_borrow_with_hint::<I>(k, t, p);
}
RS
    vf_reject 'error: Cannot prove condition\. \(Cannot prove rustc_has_local_trait\(I_typeid,' 'iter::end_borrow_with_hint::<I>(k, t, p);' "--extern outside=liboutside.rlib"
done

replace_once "$source_file" 'Iterator + outside::iter::TrustedLen' 'Iterator + crate::iter::TrustedLen'
zip_run "$zip_logs/M13-local-control.log" "$zip_tools/bin/verifast" "${zip_opts[@]}" -ignore_unwind_paths -rustc_args "$zip_rust_args -C debug-assertions=on" "$crate"
zip_require "$zip_logs/M13-local-control.log" '0 errors found ('
zip_require "$zip_logs/M13-local-control.log" "Verifying function 'iter::adapters::zip::mint_without_local_bound'"

private_error='error: Cannot prove condition\. \(Cannot prove iter::adapters::zip::non_tra_zip_domain\(A_typeid, B_typeid\) <==> true'
for variant in caller pointer public forwarder contract; do
    fresh "M14-$variant"
    expected=$private_error
    case "$variant" in
        caller|pointer)
            cat >> "$source_file" <<'RS'
fn unverified_call<A: TrustedLen, B: TrustedLen, F: FnMut(usize, (A::Item, B::Item)) -> usize>(z: Zip<A, B>, f: F) {
RS
            if [[ $variant == caller ]]; then
                echo '    let _ = SpecFold::spec_fold(z, 0, f);' >> "$source_file"
            else
                echo '    let _ = <Zip<A, B> as SpecFold>::spec_fold::<usize, F>;' >> "$source_file"
            fi
            echo '}' >> "$source_file" ;;
        public) replace_once "$source_file" 'trait SpecFold: Iterator {' 'pub trait SpecFold: Iterator {' ;;
        forwarder) replace_once "$source_file" 'SpecFold::spec_fold(self, init, f)' 'core::hint::black_box(&self); SpecFold::spec_fold(self, init, f)' ;;
        contract)
            replace_once "$source_file" 'req non_tra_zip_domain::<A, B>() == true' 'req false &*& non_tra_zip_domain::<A, B>() == true'
            expected='error: (Cannot prove condition\. \(Cannot prove false|Assertion might not hold)' ;;
    esac
    vf_reject "$expected" "$zip_fold': Function prototype implementation check"
done

fresh M15
cat >> "$case_dir/verified/smoke.rs" <<'RS'
unsafe impl super::TrustedRandomAccessNoCoerce for Option<usize> { const MAY_HAVE_SIDE_EFFECT: bool = false; }
RS
vf_reject 'error: Cannot prove condition\. \(Cannot prove iter::adapters::zip::non_tra_zip_domain\(std::option::Option_type_info' "Verifying function 'iter::adapters::zip::smoke::finite'" '--cfg zip_smoke'

# A generic bound can still select the narrower override at monomorphization.
# Its annotated default body cannot supply the result of this call.
fresh_empty final-dispatch-domain
cat > "$case_dir/dispatch.rs" <<'RS'
#![allow(incomplete_features)]
#![feature(specialization)]
pub trait Base {}
pub trait Narrow: Base {}
pub struct Wrapper<T>(T);
pub trait Value { fn value() -> u8; }
impl<T: Base> Value for Wrapper<T> {
    default fn value() -> u8
    //@ req true;
    //@ ens result == 0;
    { 0 }
}
impl<T: Narrow> Value for Wrapper<T> {
    fn value() -> u8 { 1 }
}
pub fn read<T: Base>() -> u8
//@ req true;
//@ ens result == 0;
{
    <Wrapper<T> as Value>::value()
}
RS
cat > "$case_dir/value.rsspec" <<'SPEC'
trait Value {
    fn value() -> u8;
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens true;
}
SPEC
negative 'error: Cannot prove condition\. \(Cannot prove \$_0 = 0\.\)' "Verifying function 'read'" \
    "$zip_tools/bin/verifast" -skip_specless_fns -ignore_unwind_paths -extern_spec "=$case_dir/value.rsspec" \
    -rustc_args '--edition 2021' "$case_dir/dispatch.rs"

(( rejections == 26 )) || { echo "Expected 26 mutation diagnostics, observed $rejections" >&2; exit 1; }
printf 'PASS %d expected rejections\n' "$rejections"
