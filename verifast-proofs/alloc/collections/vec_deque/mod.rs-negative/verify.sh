#!/usr/bin/env bash
set -euo pipefail

case $# in
    0) ;;
    1) [[ $1 == --all ]] || { echo 'Usage: bash verify.sh [--all]' >&2; exit 2; } ;;
    *) echo 'Usage: bash verify.sh [--all]' >&2; exit 2 ;;
esac

negative=$(cd "$(dirname "$0")" && pwd)
source "$negative/../mod.rs/suite.sh"
stage_vec_deque

deque=collections/vec_deque/mod.rs
drain=collections/vec_deque/drain.rs
raw=raw_vec/mod.rs
deque_type='collections::vec_deque::VecDeque::<T, A>'
drain_type="collections::vec_deque::drain::Drain<'_, T, A>"
completed=0

# Match one exact line inside one named function, with the original indentation.
# The explicit boundary keeps identical statements in other methods untouched.
replace() {
    local file=$1 signature=$2
    VF_OLD=$3 VF_NEW=$4 awk -v signature="$signature" '
        !inside && index($0, signature) {
            sections++
            inside=1
            match($0, /^[[:space:]]*/)
            indent=substr($0, 1, RLENGTH)
        }
        inside && $0 == ENVIRON["VF_OLD"] {
            hits++
            if (ENVIRON["VF_NEW"] != "") print ENVIRON["VF_NEW"]
            next
        }
        { print }
        inside && $0 == indent "}" { inside=0 }
        END { if (sections != 1 || hits != 1) exit 1 }
    ' "$file" > replacement || {
        printf '%s: expected one occurrence of %s in %s\n' "$file" "$3" "$signature" >&2
        return 1
    }
    if cmp -s "$file" replacement; then
        printf '%s: mutation made no change\n' "$file" >&2
        return 1
    fi
    mv replacement "$file"
}

fail() {
    printf 'FAIL  %s\n' "$1" >&2
    diagnostic "$2" >&2
    exit 1
}

compile() {
    rustc +"$nightly" "${rust_args[@]}" --crate-type=rlib --emit=metadata -o compiled.rmeta "$1/lib.rs" > compile.log 2>&1 ||
        fail "$label did not compile" compile.log
}

positive_log() {
    grep -Eq "$2" "$1" || fail "control $1" "$1"
}

reject() {
    local stage=$1 expected=$2 log=$3
    shift 3
    if "$@" > "$log" 2>&1; then
        fail "$label accepted by $stage" "$log"
    fi
    local message
    message=$(diagnostic "$log")
    if [[ ! $message =~ $expected ]]; then
        printf 'Expected %s diagnostic matching %s\n' "$stage" "$expected" >&2
        fail "$label" "$log"
    fi
}

report() {
    local message
    message=$(diagnostic "$2")
    printf 'PASS  %s [%s] %.220s\n' "$label" "$1" "$message"
}

begin() {
    label=$1
    tree=${2:-verified}
    if [[ -d case ]]; then rm -rf -- case; fi
    cp -R "$tree" case
    completed=$((completed + 1))
}

focus() {
    local file=$1 signature=$2 line
    line=$(awk -v signature="$signature" 'index($0, signature) {print NR}' "case/$file")
    [[ $line =~ ^[0-9]+$ ]] || { printf 'Ambiguous focus in %s: %s\n' "$file" "$signature" >&2; return 1; }
    run_vf case -focus "case/$file:$line"
}

reject_vf() {
    local file=$1 signature=$2 target=$3 expected=$4
    compile case
    reject VeriFast "$expected" case.vf focus "$file" "$signature"
    require_log case.vf "Verifying function '$target'" || fail "$label targeted body" case.vf
    report VeriFast case.vf
}

deque_case() {
    local method=$1 signature=$2 old=$3 new=$4 expected=$5
    replace "case/$deque" "$signature" "$old" "$new"
    reject_vf "$deque" "$signature" "$deque_type::$method" "$expected"
}

label=control
audit_assumptions verified
audit_wrappers verified
run_refinement --ignore-directives original/lib.rs with-directives/lib.rs > control-stage1.rc 2>&1 ||
    fail 'control Stage 1 RC' control-stage1.rc
positive_log control-stage1.rc '^No refinement errors found$'
run_refinement with-directives/lib.rs verified/lib.rs > control-stage2.rc 2>&1 ||
    fail 'control Stage 2 RC' control-stage2.rc
positive_log control-stage2.rc '^No refinement errors found$'
printf 'PASS  unmodified refinement controls and audited snapshots\n'

begin N01
deque_case buffer_read 'unsafe fn buffer_read(' \
    '        let loaded = unsafe { ptr::read(base.add(off.as_index())) };' \
    '        let loaded = unsafe { ptr::read(base.add(off.as_index() + 1)) };' \
    'Potential arithmetic overflow.*\+ 1'

begin N02
read_signature='unsafe fn buffer_read('
replace "case/$deque" "$read_signature" \
    '        [?q]lifetime_token(?storage) &*& points_to_at_lft(storage, deque_base(d) + off.0, ?value) &*& <T>.own(currentThread, value);' \
    '        [?q]lifetime_token(?storage) &*& points_to_at_lft_(storage, deque_base(d) + off.0, none);'
replace "case/$deque" "$read_signature" \
    '    ens *self |-> d &*& [q]lifetime_token(storage) &*& points_to_at_lft(storage, deque_base(d) + off.0, value) &*& result == value &*& <T>.own(currentThread, result);' \
    '    ens *self |-> d &*& [q]lifetime_token(storage) &*& points_to_at_lft_(storage, deque_base(d) + off.0, none) &*& <T>.own(currentThread, result);'
replace "case/$deque" "$read_signature" \
    '        //@ open_points_to_at_lft(p + off.0, q);' \
    '        //@ open_points_to_at_lft_(p + off.0, q);'
replace "case/$deque" "$read_signature" \
    '        //@ points_to_limits(p + off.0);' \
    '        //@ points_to__limits(p + off.0);'
reject_vf "$deque" "$read_signature" "$deque_type::buffer_read" \
    "Cannot prove that 'none' is not an instance of constructor 'none'"

begin N03
deque_case buffer_write 'unsafe fn buffer_write(' \
    '            let ptr = base.add(off.as_index());' \
    '            let ptr = base.add(off.as_index() + 1);' \
    'No matching heap chunks: points_to_'

begin N04
deque_case buffer_range 'unsafe fn buffer_range(' \
    '        unsafe { base.add(range.start).cast_slice(range.end - range.start) }' \
    '        unsafe { base.add(range.start).cast_slice(range.end - range.start + 1) }' \
    'Potential arithmetic overflow.*get_std::ops::Range_end'

begin N05
deque_case abort_shrink 'unsafe fn abort_shrink(' \
    '                self.copy(' \
    '                self.copy_nonoverlapping(' \
    'Cannot prove sizeof\(T_typeid\) = 0 \|\|'

begin N06
deque_case copy_slice 'unsafe fn copy_slice(' \
    '                        data' \
    '                        data.add(1)' \
    'Pointer may be out of bounds'

begin N07
deque_case push_unchecked 'unsafe fn push_unchecked(' \
    '        self.len += 1;' \
    '        self.len += 2;' \
    'Potential arithmetic overflow.*VecDeque_len.*\+ 2'

begin N08
deque_case handle_capacity_increase 'unsafe fn handle_capacity_increase(' \
    '                let new_head = WrappedIndex::from_arbitrary_number(new_capacity - head_len);' \
    '                let new_head = WrappedIndex::from_arbitrary_number(new_capacity - head_len + 1);' \
    'Cannot prove .*old_capacity.*<= cap'

begin N09
replace "case/$raw" "unsafe fn finish_grow<" \
    '                        assume(take(allocLayout.size(), bytes) == before);' ''
reject_vf "$raw" "unsafe fn finish_grow<" 'raw_vec::RawVecInner::<A>::finish_grow' \
    'Cannot prove take\(length\(before\), .*\) = before'

begin N10
deque_case from_contiguous_raw_parts_in 'unsafe fn from_contiguous_raw_parts_in(' \
    '        in_ring(initialized.start, capacity) == true &*&' \
    '        (in_ring(initialized.start, capacity) || initialized.start == capacity) == true &*&' \
    'Cannot prove.*in_ring'

begin N11
deque_case abort_shrink 'unsafe fn abort_shrink(' \
    '                self.head = old_head;' \
    '                self.head = WrappedIndex::zero();' \
    'Cannot prove .* = abort_head'

begin N12
replace "case/$deque" 'unsafe fn dropper_drop_body__VeriFast_wrapper<' \
    '    unsafe { ptr::drop_in_place(dropper.0) };' ''
reject_vf "$deque" 'unsafe fn dropper_drop_body__VeriFast_wrapper<' \
    'collections::vec_deque::dropper_drop_body__VeriFast_wrapper' 'Function leaks heap chunks:.*(slice_own|own)'

begin N13
replace "case/$drain" 'fn next(&mut self)' '        self.remaining -= 1;' ''
reject_vf "$drain" 'fn next(&mut self)' \
    "collections::vec_deque::drain::<$drain_type as core::iter::Iterator>::next" \
    'Cannot prove .* = drain_after_read'

begin N14
replace "case/$drain" 'unsafe fn drain_publish_tail__VeriFast_wrapper<' \
    '    source_deque.len = new_len;' '    source_deque.len = new_len + 1;'
reject_vf "$drain" 'unsafe fn drain_publish_tail__VeriFast_wrapper<' \
    'collections::vec_deque::drain::drain_publish_tail__VeriFast_wrapper' 'Cannot prove .*new_len \+ 1.*<= cap'

begin N15
cat >> "case/$deque" <<'RS'

unsafe fn zst_ownership<T, A: Allocator>(deque: VecDeque<T, A>)
//@ req thread_token(currentThread) &*& <VecDeque<T, A>>.own(currentThread, deque) &*& deque.len == 0 &*& std::mem::size_of::<T>() == 0;
//@ ens thread_token(currentThread);
//@ on_unwind_ens false;
{
    //@ open <VecDeque<T, A>>.own(currentThread, deque);
    //@ close <VecDeque<T, A>>.own(currentThread, deque);
}
RS
focus "$deque" 'unsafe fn zst_ownership<' > case.control || fail "$label control" case.control
positive_log case.control '^0 errors found([[:space:]]|$)'
replace "case/$deque" 'unsafe fn zst_ownership<' \
    '    //@ open <VecDeque<T, A>>.own(currentThread, deque);' \
    $'    //@ open <VecDeque<T, A>>.own(currentThread, deque);\n    //@ assert false;'
reject_vf "$deque" 'unsafe fn zst_ownership<' 'collections::vec_deque::zst_ownership' 'Assertion might not hold.*Cannot prove false'

begin N16
deque_case rotate_left_inner 'unsafe fn rotate_left_inner(' \
    '    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d) &*& mid <= d.len / 2;' \
    '    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);' \
    'Cannot prove \(mid \+ mid\) <= cap'

begin N17
stage_client case
focus "$drain" 'unsafe fn shared_byte<' > case.control 2>&1 || fail "$label control" case.control
positive_log case.control '^0 errors found([[:space:]]|$)'
# Let the verifier diagnose the write permission after rustc accepts the fixture.
replace "case/$drain" 'unsafe fn shared_byte<' \
    "unsafe fn shared_byte<'a>(deque: &'a VecDeque<u8>) -> u8" \
    $'#[allow(invalid_reference_casting)]\n'"unsafe fn shared_byte<'a>(deque: &'a VecDeque<u8>) -> u8"
replace "case/$drain" 'unsafe fn shared_byte<' \
    '    let read = unsafe { *data };' \
    $'    unsafe { *(data as *mut u8) = 0 };\n    let read = unsafe { *data };'
reject_vf "$drain" 'unsafe fn shared_byte<' 'collections::vec_deque::drain::shared_byte' \
    'No matching heap chunks: points_to_<u8>'

begin N18 original
replace "case/$deque" 'pub const fn len(&self)' '        self.len' '        self.len + 1'
compile case
# The Stage 1 checker sees a changed input source with the original directives tree.
reject 'Stage 1 RC' 'ERROR: In function .*::len, cannot prove that .* refines' case.rc \
    run_refinement --ignore-directives case/lib.rs with-directives/lib.rs
require_log case.rc "Checking function body $deque_type::len" || fail "$label targeted body" case.rc
cp -R verified stage2-case
replace "stage2-case/$deque" 'pub const fn len(&self)' '        let result = self.len;' '        let result = self.len + 1;'
compile stage2-case
reject 'Stage 2 RC' 'ERROR: In function .*::len, cannot prove that .* refines' case.rc \
    run_refinement with-directives/lib.rs stage2-case/lib.rs
require_log case.rc "Checking function body $deque_type::len" || fail "$label targeted body" case.rc
report 'Stage 1 + Stage 2 RC' case.rc

begin N19
signature='pub fn reserve_exact('
focus "$deque" "$signature" > case.control 2>&1 || fail "$label control" case.control
positive_log case.control '^0 errors found([[:space:]]|$)'
require_rust_body case.control control-stage2.rc "$deque_type::reserve_exact"
replace "case/$deque" "$signature" \
    '    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);' ''
replace "case/$deque" "$signature" \
    '    //@ ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out) &*& out.len == d.len &*& deque_cap(d) <= deque_cap(out) &*& d.len + additional <= deque_cap(out) &*& (deque_cap(out) == deque_cap(d) || deque_cap(out) == d.len + additional);' ''
replace "case/$deque" "$signature" '    //@ on_unwind_ens false;' ''
replace "case/$deque" "$signature" '    /*@ safety_proof { call(); } @*/' ''
compile case
run_refinement with-directives/lib.rs case/lib.rs > case.rc 2>&1 || fail "$label Stage 2 RC" case.rc
positive_log case.rc '^No refinement errors found$'
focus "$deque" "$signature" > case.vf 2>&1 || fail "$label VeriFast" case.vf
positive_log case.vf '^0 errors found([[:space:]]|$)'
reject 'double log gate' "Missing in case.vf: Verifying function '.*::reserve_exact'" case.gate \
    require_rust_body case.vf case.rc "$deque_type::reserve_exact"
report 'double log gate' case.gate

begin N20
replace "case/$deque" 'unsafe fn rotate_left_inner(' \
    '        //@ div_rem_nonneg(d.len, 2);' \
    $'        //@ div_rem_nonneg(d.len, 2);\n        //@ assume(true);'
compile case
if audit_assumptions case > case.audit 2>&1; then fail "$label accepted by assumption audit" case.audit; fi
grep -Fxq '+collections/vec_deque/mod.rs|rotate_left_inner|assume(true);' case.audit ||
    fail "$label assumption whitelist" case.audit
# Also verify multi-line assumption continuation edits cannot slip past the whitelist.
rm -rf case-cont
cp -R verified case-cont
replace "case-cont/$drain" 'lem drain_upcast_header<' \
    '            collections::vec_deque::VecDeque::<T1, A1> { head: upcast(source.head), len: upcast(source.len), buf: upcast(source.buf) });' \
    '            collections::vec_deque::VecDeque::<T1, A1> { head: upcast(source.head), len: upcast(source.len), buf: upcast(source.buf) } && false);'
compile case-cont
if audit_assumptions case-cont > case-cont.audit 2>&1; then
    fail "$label accepted mutated continuation line" case-cont.audit
fi
grep -Fq 'collections/vec_deque/drain.rs|drain_upcast_header|' case-cont.audit ||
    fail "$label continuation line whitelist" case-cont.audit
rm -rf case-cont case-cont.audit
printf 'PASS  %s [assumption whitelist] rejected extra statement and multi-line continuation edit\n' "$label"

printf 'PASS  %d/20 VecDeque negative cases\n' "$completed"
(( completed == 20 ))
