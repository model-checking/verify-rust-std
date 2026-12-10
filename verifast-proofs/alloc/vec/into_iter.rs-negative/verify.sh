#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/../into_iter.rs/suite.sh"

if (( $# )); then
    printf 'Usage: bash verify.sh\n' >&2
    exit 2
fi

stage_vec
audit_into_iter_bridge
audit_assumptions
audit_wrappers
passed=0

typecheck() {
    local tree=$1
    shift
    rustc +"$nightly" "$@" --crate-type=rlib --emit=metadata \
        -o mutant.rmeta "$tree/lib.rs" > mutant.rustc 2>&1 || { diagnostic mutant.rustc; exit 1; }
}

# Each literal replacement must match exactly one site inside the named body.
replace_line() {
    local file=$1 method=$2 before=$3 after=$4
    awk -v method="$method" -v before="$before" -v after="$after" '
        /^(    )?(pub(\([^)]*\))? )?(default )?(const )?(unsafe )?fn / {
            active = index($0, method) != 0
        }
        active && index($0, before) {
            pos = index($0, before)
            $0 = substr($0, 1, pos - 1) after substr($0, pos + length(before))
            matches++
        }
        { print }
        END { if (matches != 1) exit 1 }
    ' "$file" > mutation.rs
    mv -- mutation.rs "$file"
}

scope_line() {
    awk -v method="$2" '
        index($0, method) { print NR; matches++ }
        END { if (matches != 1) exit 1 }
    ' "$1"
}

vf_failure() {
    local label=$1 file=$2 method=$3 expected=$4 mode=${5:-abort}
    local line log="$label.vf" result=0
    line=$(scope_line "$file" "$method")
    if [[ $mode == unwind ]]; then
        set_unwind_args
        typecheck unwind-verified "${unwind_args[@]}"
        run_unwind_vf "$file:$line" > "$log" 2>&1 || result=$?
    elif [[ $mode == smoke ]]; then
        typecheck smoke-verified "${rustc_args[@]}"
        run_vf_tree smoke-verified -focus "$file:$line" > "$log" 2>&1 || result=$?
    else
        typecheck verified "${rustc_args[@]}"
        run_vf -focus "$file:$line" > "$log" 2>&1 || result=$?
    fi
    if (( result == 0 )) || ! awk -v site="$file($line," '
        index($0, site) && /Verifying function / { found=1 }
        END { exit !found }
    ' "$log" ||
        ! grep -Eq "error: ($expected)" "$log"; then
        printf 'FAIL  %s did not reach its expected proof failure\n' "$label" >&2
        diagnostic "$log" >&2
        exit 1
    fi
    printf 'PASS  %s (%s)\n' "$label" "$mode"
    (( ++passed ))
}

iter=verified/vec/into_iter.rs
cp -- "$iter" clean-into-iter.rs

replace_line "$iter" 'fn next_back(' '            self.ptr.as_ptr()' '            self.end'
vf_failure next_back_zst "$iter" 'fn next_back(' 'No matching heap chunks|Cannot prove'
cp -- clean-into-iter.rs "$iter"

# Move the Rust cursor changes after drop_in_place, leaving the ordering
# assertion and the rest of the proof at their original program points.
awk '
    /^    fn advance_by</ { active=1 }
    active && /^        if T::IS_ZST \{$/ { buffering=1 }
    buffering {
        changed[++lines]=$0
        if ($0 == "        }") buffering=0
        next
    }
    { print }
    active && /^            ptr::drop_in_place\(to_drop\);$/ {
        getline
        print
        print "        //@ open_points_to(self);"
        for (i=1; i<=lines; i++) {
            if (changed[i] !~ /^[[:space:]]*\/\/@/) print changed[i]
        }
        print "        //@ close_points_to(self);"
        active=0; matches++
    }
    END { if (matches != 1 || lines == 0) exit 1 }
' "$iter" > mutation.rs
mv -- mutation.rs "$iter"
vf_failure advance_by_drop_first "$iter" 'fn advance_by<' 'No matching heap chunks|Cannot prove'
cp -- clean-into-iter.rs "$iter"

replace_line "$iter" 'fn advance_back_by<' 'dangling__VeriFast_wrapper::<T>().as_ptr().cast_slice(step_size)' \
    'cast_mut__VeriFast_wrapper(self.end).cast_slice(step_size)'
vf_failure advance_back_by_zst_end "$iter" 'fn advance_back_by<' 'No matching heap chunks|Cannot prove'
cp -- clean-into-iter.rs "$iter"

stage_unwind
strict_iter=unwind-verified/vec/into_iter.rs
cp -- "$strict_iter" clean-strict-into-iter.rs
replace_line "$strict_iter" 'fn forget_allocation_drop_remaining(' 'self.cap = 0;' ''
replace_line "$strict_iter" 'fn forget_allocation_drop_remaining(' 'self.buf = empty_buf;' ''
replace_line "$strict_iter" 'fn forget_allocation_drop_remaining(' 'let empty = RawVec::new();' 'let empty = RawVec::<T>::new();'
vf_failure forget_without_reset "$strict_iter" 'fn forget_allocation_drop_remaining(' 'No matching heap chunks|Cannot prove|Assertion might not hold' unwind
cp -- clean-strict-into-iter.rs "$strict_iter"

# Move `iter.ptr` advancement after `f(accum, tmp)` in `IntoIter::fold`.
# On callback unwind, the moved element would still sit in `iter`, causing a double-drop.
awk '
    /^    pub\(crate\) fn forget_remaining_elements_and_dealloc\(self\)$/ { in_dealloc=1 }
    in_dealloc && $0 == "    //@ on_unwind_ens thread_token(currentThread);" {
        print "    //@ on_unwind_ens false;"
        in_dealloc=0; dealloc_replaced++; next
    }
    /^    fn fold<B, F>\(/ { active=1 }
    active && /^                    iter\.ptr = unsafe \{ non_null_increment__VeriFast_wrapper\(iter\.ptr\) \};$/ {
        saved=$0; removed++; next
    }
    active && removed == 1 && /^                    accum = unsafe \{ fold_element__VeriFast_wrapper\(&mut f, accum, tmp\) \};$/ {
        print
        print "                    //@ open_points_to(iter_addr);"
        print saved
        print "                    //@ close_points_to(iter_addr);"
        inserted++; active=0; next
    }
    { print }
    END { if (dealloc_replaced != 1 || removed != 1 || inserted != 1) exit 1 }
' "$strict_iter" > mutation.rs
mv -- mutation.rs "$strict_iter"
vf_failure fold_advance_after_callback "$strict_iter" 'fn fold<B, F>(' 'No matching heap chunks|Cannot prove|Assertion might not hold' unwind
cp -- clean-strict-into-iter.rs "$strict_iter"

replace_line "$iter" 'unsafe fn drop_with_guard<' 'ptr::drop_in_place(remaining);' ''
vf_failure into_iter_drop_skip_elems "$iter" 'unsafe fn drop_with_guard<' 'No matching heap chunks|Cannot prove|Leak check|Function leaks heap chunks'
cp -- clean-into-iter.rs "$iter"

awk '
    /impl<.*> Drop for IntoIterDropGuard/ { in_guard=1 }
    in_guard && index($0, "(*self.0).dealloc_only();") {
        sub(/\(\*self\.0\)\.dealloc_only\(\);/, "")
        matches++; in_guard=0
    }
    { print }
    END { if (matches != 1) exit 1 }
' "$iter" > mutation.rs
mv -- mutation.rs "$iter"
drop_guard_line=$(awk '
    /impl<.*> Drop for IntoIterDropGuard/ { in_guard=1; next }
    in_guard && /fn drop\(&mut self\)/ { print NR; matches++; in_guard=0 }
    END { if (matches != 1) exit 1 }
' "$iter")
typecheck verified "${rustc_args[@]}"
result=0
run_vf -focus "$iter:$drop_guard_line" > into_iter_drop_skip_dealloc.vf 2>&1 || result=$?
if (( result == 0 )) || ! awk -v site="$iter($drop_guard_line," '
    index($0, site) && /Verifying function / { found=1 }
    END { exit !found }
' into_iter_drop_skip_dealloc.vf ||
    ! grep -Eq 'error: (No matching heap chunks|Cannot prove|Leak check|Function leaks heap chunks)' into_iter_drop_skip_dealloc.vf; then
    printf 'FAIL  into_iter_drop_skip_dealloc did not reach its expected proof failure\n' >&2
    diagnostic into_iter_drop_skip_dealloc.vf >&2
    exit 1
fi
printf 'PASS  into_iter_drop_skip_dealloc (abort)\n'
(( ++passed ))
cp -- clean-into-iter.rs "$iter"

extract=verified/vec/extract_if.rs
cp -- "$extract" clean-extract-if.rs
replace_line "$extract" 'fn next<' 'add(i - self.del)' 'add(i - self.del + 1)'
vf_failure extract_hole_offset "$extract" 'fn next<' 'No matching heap chunks: array_<T>.*\(\(idx - del\) \+ 1\)'
cp -- clean-extract-if.rs "$extract"

strict_extract=unwind-verified/vec/extract_if.rs
# Move only the Rust update. The saved callback frame still refers to the
# original slot, so the unwind postcondition must reject the new cursor.
awk '
    /fn next</ { active=1 }
    active && /drained = unsafe \{ call_extract_pred__VeriFast_wrapper/ {
        print "                self.idx += 1;"; inserted++
    }
    active && /^            self\.idx \+= 1;$/ { removed++; active=0; next }
    { print }
    END { if (inserted != 1 || removed != 1) exit 1 }
' "$strict_extract" > mutation.rs
mv -- mutation.rs "$strict_extract"
vf_failure extract_advance_before_predicate "$strict_extract" 'fn next<' 'No matching heap chunks: .*extract_callback' unwind

awk '
    /^    pub\(crate\) fn into_vecdeque\(/ { active=1 }
    active && /^        let initialized = if T::IS_ZST \|\| \{$/ {
        print "        let initialized = if T::IS_ZST {"
        while (getline && $0 != "        } {") {}
        active=0; matches++
        next
    }
    { print }
    END { if (matches != 1) exit 1 }
' "$iter" > mutation.rs
mv -- mutation.rs "$iter"
vf_failure vecdeque_without_empty_guard "$iter" 'fn into_vecdeque(' 'Assertion might not hold.*values = nil'
cp -- clean-into-iter.rs "$iter"

replace_line "$iter" 'fn __iterator_get_unchecked(' '0 <= i &*& i < length(values)' '0 <= i &*& i <= length(values)'
vf_failure get_unchecked_at_len "$iter" 'fn __iterator_get_unchecked(' 'No matching heap chunks|Cannot prove'
cp -- clean-into-iter.rs "$iter"

extend=verified/vec/spec_extend.rs
cp -- "$extend" clean-extend.rs
replace_line "$extend" 'fn append_into_iter__VeriFast_wrapper' 'input.forget_remaining_elements_and_dealloc();' ''
vf_failure extend_without_forget "$extend" 'fn append_into_iter__VeriFast_wrapper' 'No matching heap chunks|Cannot prove|Leak check|Assertion might not hold|Function leaks heap chunks'
cp -- clean-extend.rs "$extend"

vec=verified/vec/mod.rs
cp -- "$vec" clean-vec.rs
replace_line "$vec" 'fn shift_left__VeriFast_wrapper' 'ptr::copy(src, dst, count)' 'core::ptr::copy_nonoverlapping(src, dst, count)'
vf_failure from_iter_nonoverlapping_copy "$vec" 'fn shift_left__VeriFast_wrapper' 'No matching heap chunks|Cannot prove'
cp -- clean-vec.rs "$vec"

nested=verified/vec/spec_from_iter_nested.rs
cp -- "$nested" clean-nested.rs
replace_line "$nested" 'fn initialize_first__VeriFast_wrapper' 'ptr::write(seed.as_mut_ptr(), element);' 'seed.set_len(1);'
awk '
    /fn initialize_first__VeriFast_wrapper/ { active=1 }
    active && /close vec::initialized_growth/ { written=1 }
    active && written && /seed.set_len\(1\);/ {
        sub(/seed.set_len\(1\);/, "ptr::write(seed.as_mut_ptr(), element);")
        active=0; matches++
    }
    { print }
    END { if (matches != 1) exit 1 }
' "$nested" > mutation.rs
mv -- mutation.rs "$nested"
vf_failure set_len_before_write "$nested" 'fn initialize_first__VeriFast_wrapper' 'No matching heap chunks|Cannot prove'
cp -- clean-nested.rs "$nested"

filled=verified/vec/spec_from_elem.rs
cp -- "$filled" clean-filled.rs
replace_line "$filled" 'fn repeated_byte__VeriFast_wrapper' 'v.set_len(n);' 'v.set_len(n + 1);'
vf_failure u8_set_len_too_large "$filled" 'fn repeated_byte__VeriFast_wrapper' 'No matching heap chunks|Cannot prove|Potential arithmetic overflow'
cp -- clean-filled.rs "$filled"

# Native refinement is tested with a valid Rust runtime change in verified/.
replace_line "$iter" 'fn __iterator_get_unchecked(' 'non_null_add__VeriFast_wrapper(self.ptr, i)' \
    'non_null_add__VeriFast_wrapper(self.ptr, i.wrapping_add(1))'
typecheck verified "${rustc_args[@]}"
if run_refinement with-directives/lib.rs verified/lib.rs > refinement-mutant.rc 2>&1 ||
    [[ $(awk '/^Checking function body / { last=$0 } END { print last }' refinement-mutant.rc) != \
        'Checking function body <vec::into_iter::IntoIter<T, A> as core::iter::Iterator>::__iterator_get_unchecked' ]]; then
    printf 'FAIL  verified-only implementation change escaped refinement\n' >&2
    diagnostic refinement-mutant.rc >&2
    exit 1
fi
printf 'PASS  verified-only implementation change (refinement)\n'
(( ++passed ))
cp -- clean-into-iter.rs "$iter"

for premise in true false; do
    printf '\n//@ assume (%s);\n' "$premise" >> "$iter"
    typecheck verified "${rustc_args[@]}"
    if audit_assumptions > "$premise.audit" 2>&1; then
        printf 'FAIL  unregistered assumption %s escaped audit\n' "$premise" >&2
        exit 1
    fi
    if [[ $premise == false ]]; then
        grep -Fq 'forbidden false assumption' "$premise.audit"
    else
        grep -Fq '|assume (true);' "$premise.audit"
    fi
    printf 'PASS  unregistered assumption %s (audit)\n' "$premise"
    (( ++passed ))
    cp -- clean-into-iter.rs "$iter"
done

stage_smoke
client=smoke-verified/vec/into_iter.rs
replace_line "$client" 'fn collect_underreporting(' 'drop(result);' 'drop(result); //@ assert false;'
vf_failure smoke_false_after_return "$client" 'fn collect_underreporting(' 'Assertion might not hold|Cannot prove' smoke

printf 'PASS  %s negative cases\n' "$passed"
