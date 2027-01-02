#!/usr/bin/env bash
set -euo pipefail
negative=$(cd "$(dirname "$0")" && pwd)
source "$negative/../mod.rs/suite.sh"
stage_vec
audit_assumptions original verified
audit_wrappers verified
printf 'PASS  staged assumptions, wrappers and support audit\n'
printf 'PASS  source snapshots\n'

run_case() {
    local label=$1 file=$2 signature=$3 target=$4 expected=${5:-}
    local line log=$label.vf
    line=$(grep -nF "$signature" "case/$file" | cut -d: -f1)
    [[ $line =~ ^[0-9]+$ ]]
    if run_vf case -focus "case/$file:$line" > "$log" 2>&1; then
        [[ -z $expected ]] || { printf 'Unexpected verification success: %s\n' "$label" >&2; return 1; }
        require_log "$log" '0 errors found'
    else
        [[ -n $expected ]] || { diagnostic "$log"; return 1; }
        require_log "$log" "$expected" || { diagnostic "$log"; return 1; }
    fi
    require_log "$log" "Verifying function '$target'"
    printf 'PASS  %s: %s\n' "$label" "$(diagnostic "$log")"
}

replace_line() {
    local file=$1 old=$2 new=$3
    awk -v old="$old" -v new="$new" '
        $0 == old { count++; if (length(new)) print new; next }
        { print }
        END { if (count != 1) exit 1 }
    ' "$file" > replacement
    mv replacement "$file"
}

cat > fixture-fitting.rs <<'FIXTURE'
// Appended to the vec module of a temporary crate. The allocator requested
// eight bytes and handed the caller sixteen, including three owned elements.
// Stock deallocation separately requires the permission indexed by the twelve-byte logical layout.
unsafe fn fitting_witness<A: Allocator>(ptr: NonNull<u8>, alloc: A, cap: usize) -> Vec<u8, A>
/*@
req cap == 12 &*& std::alloc::Allocator(?t, alloc, ?id) &*&
    std::alloc::alloc_block_in(id, ptr.as_ptr(), std::alloc::Layout::from_size_align(12, 1)) &*&
    array_at_lft(id.lft, ptr.as_ptr(), 3, ?elements) &*& foreach(elements, own(t)) &*&
    array_at_lft_(id.lft, ptr.as_ptr() + 3, 13, ?spare);
@*/
/*@
ens <Vec<u8, A>>.own(t, result) &*&
    result.buf.inner.alloc == alloc &*& result.buf.inner.ptr.as_ptr() == ptr.as_ptr() &*&
    result.buf.inner.cap.as_inner() == cap &*& result.len == 3;
@*/
{
    //@ std::ptr::NonNull_Sized_as_ptr(ptr);
    //@ align_of_u8();
    //@ div_rem_nonneg(ptr.as_ptr() as usize, 1);
    //@ std::alloc::alloc_block_in_aligned(ptr.as_ptr());
    /*@
    if cap <= 16 {
        array_at_lft__split(ptr.as_ptr() + 3, cap - 3);
    }
    @*/
    //@ close fitting_parts_storage(t, alloc, ptr.as_ptr(), 3, cap, 8, 16, id);
    let v = unsafe { Vec::from_parts_in(ptr, 3, cap, alloc) };
    //@ close logical_block::<u8>(id, ptr.as_ptr(), cap);
    //@ own_from_fitting_parts(t, v, cap);
    v
}
FIXTURE

cat > fixture-set-len.rs <<'FIXTURE'
// The caller at the nonempty destination in split_off. The paired run
// substitutes initialized storage at this same address before the call.
unsafe fn publish_one<A: Allocator>(other: &mut Vec<u8, A>)
/*@
req *other |-> ?v &*& v.len == 0 &*& logical_cap(v) >= 1 &*&
    raw_vec::raw_geometry(v.buf.inner, std::alloc::Layout::new::<u8>()) &*&
    std::alloc::Allocator(?t, v.buf.inner.alloc, ?id) &*&
    array_at_lft_(id.lft, v.buf.inner.ptr.as_ptr(), 1, [none]);
@*/
/*@
ens *other |-> ?w &*& w.buf == v.buf &*& w.len == 1 &*&
    raw_vec::raw_geometry(w.buf.inner, std::alloc::Layout::new::<u8>()) &*&
    std::alloc::Allocator(t, w.buf.inner.alloc, id) &*&
    initialized_growth(id.lft, t, w.buf.inner.ptr.as_ptr(), 0, 1);
@*/
{
    //@ std::ptr::NonNull_Sized_as_ptr(v.buf.inner.ptr);
    //@ close initialized_growth::<u8>(id.lft, t, v.buf.inner.ptr.as_ptr(), 0, 1);
    unsafe { other.set_len(1); }
}
FIXTURE

cat > fixture-shared.rs <<'FIXTURE'
// Read one byte through a live shared slice. The caller retains the borrow
// throughout the call, including at the mutation site.
unsafe fn read_shared_byte<'a>(view: &'a [u8], raw: *mut u8) -> u8
/*@
req view.len() == 1 &*& raw == view as *u8 &*& [?q]lifetime_token('a) &*&
    [_]points_to_shared('a, view as *u8, ?byte);
@*/
//@ ens [q]lifetime_token('a) &*& result == byte;
{
    let p = view as *const [u8] as *const u8;
    //@ open points_to_shared('a, p, byte);
    //@ open_frac_borrow('a, mk_points_to(p, byte), q / 2);
    //@ open [?f]mk_points_to::<u8>(p, byte)();
    let value = unsafe { *p };
    //@ close [f]mk_points_to::<u8>(p, byte)();
    //@ close_frac_borrow(f, mk_points_to(p, byte));
    value
}
FIXTURE

cat > fixture-drop-contract.rs <<'FIXTURE'
    //@ req (*self).len |-> ?p &*& (*self).local_len |-> ?n &*& *p |-> ?old;
    //@ ens (*self).len |-> p &*& (*self).local_len |-> n &*& *p |-> n;
    /*@
    safety_proof {
        open SetLenOnDrop_full_borrow_content::<'a>(_t, self)();
        open SetLenOnDrop_own::<'a>(_t, ?g);
        open_full_borrow(_q_a, 'a, usize_full_borrow_content(_t, g.len));
        open usize_full_borrow_content(_t, g.len)();
        call();
        close usize_full_borrow_content(_t, g.len)();
        close_full_borrow(usize_full_borrow_content(_t, g.len));
    }
    @*/
FIXTURE

cp -R verified case
for cap in 12 7 17; do
    cp verified/vec/mod.rs case/vec/mod.rs
    sed "s/^req cap == 12 /req cap == $cap /" fixture-fitting.rs >> case/vec/mod.rs
    case $cap in
        12) expected='' ;;
        7) expected='Cannot prove 8 <= (cap * sizeof(uint8_t_typeid))' ;;
        17) expected='Cannot prove (cap * sizeof(uint8_t_typeid)) <= 16' ;;
    esac
    run_case "fitting-$cap" vec/mod.rs 'unsafe fn fitting_witness' vec::fitting_witness "$expected"
done

cp verified/vec/mod.rs case/vec/mod.rs
sed 's/Layout::from_size_align(12, 1)/Layout::from_size_align(8, 1)/' fixture-fitting.rs >> case/vec/mod.rs
run_case fitting-wrong-layout vec/mod.rs 'unsafe fn fitting_witness' vec::fitting_witness 'No matching heap chunks: std::alloc::alloc_block_in'

cp verified/vec/mod.rs case/vec/mod.rs
sed 's/array_at_lft_(id.lft, v.buf.inner.ptr.as_ptr(), 1, \[none\])/array_at_lft(id.lft, v.buf.inner.ptr.as_ptr(), 1, ?vs) \&*\& foreach(vs, own(t))/' \
    fixture-set-len.rs >> case/vec/mod.rs
run_case initialized vec/mod.rs 'unsafe fn publish_one' vec::publish_one
cp verified/vec/mod.rs case/vec/mod.rs
cat fixture-set-len.rs >> case/vec/mod.rs
run_case uninitialized vec/mod.rs 'unsafe fn publish_one' vec::publish_one 'No matching heap chunks: points_to_at_lft<u8>'

truncate='vec::Vec::<T, A>::truncate'
cp verified/vec/mod.rs case/vec/mod.rs
run_case truncate-control vec/mod.rs 'pub fn truncate(' "$truncate"
replace_line case/vec/mod.rs '            ptr::drop_in_place(s);' ''
run_case truncate-omit-drop vec/mod.rs 'pub fn truncate(' "$truncate" 'Function leaks heap chunks: slice_own'
cp verified/vec/mod.rs case/vec/mod.rs
replace_line case/vec/mod.rs '            self.len = len;' ''
run_case truncate-stale-length vec/mod.rs 'pub fn truncate(' "$truncate" 'No matching heap chunks: vec::parts_storage'

cp verified/vec/mod.rs case/vec/mod.rs
retain='vec::Vec::<T, A>::retain_mut'
run_case retain-control vec/mod.rs 'pub fn retain_mut<F>' "$retain"
replace_line case/vec/mod.rs '        unsafe { g.v.set_len(g.write) };' '        unsafe { g.v.set_len(g.original_len) };'
# Use the new operand in the set_len precondition. The proof must then fail
# when trying to recover ownership of original_len initialized elements.
for assertion in open close; do
    replace_line case/vec/mod.rs \
        "        //@ $assertion initialized_growth(alloc_id.lft, currentThread, data, v.len, final_len);" \
        "        //@ $assertion initialized_growth(alloc_id.lft, currentThread, data, v.len, original_len);"
done
run_case retain-length-ownership vec/mod.rs 'pub fn retain_mut<F>' "$retain" 'No matching heap chunks: array_at_lft<T>'

cp verified/vec/mod.rs case/vec/mod.rs
replace_line case/vec/mod.rs \
    '            <F>.own(currentThread, same_bucket) &*& 1 <= first_duplicate &*& first_duplicate < v.len; @*/' \
    '            <F>.own(currentThread, same_bucket) &*& first_duplicate < v.len; @*/'
run_case dedup-zero-first vec/mod.rs 'unsafe fn dedup_tail<F>' 'vec::Vec::<T, A>::dedup_tail' 'Cannot prove 1 <= first_duplicate'

cp verified/vec/mod.rs case/vec/mod.rs
cat fixture-shared.rs >> case/vec/mod.rs
run_case shared-read vec/mod.rs 'unsafe fn read_shared_byte' vec::read_shared_byte
replace_line case/vec/mod.rs '    let value = unsafe { *p };' \
    $'    unsafe { *raw = 0; }\n    let value = unsafe { *p };'
run_case shared-write vec/mod.rs 'unsafe fn read_shared_byte' vec::read_shared_byte 'No matching heap chunks: points_to_<u8>(raw, _)'

cp verified/vec/mod.rs case/vec/mod.rs
guard=vec/set_len_on_drop.rs
awk -v contract="fixture-drop-contract.rs" '
    /^impl Drop for SetLenOnDrop/ {
        sub(/impl Drop/, "impl<\047a> Drop")
        sub(/\047_>/, "\047a>")
        in_drop=1
    }
    in_drop && $0 == "    fn drop(&mut self) {" {
        print "    fn drop(&mut self)"
        while ((getline line <contract) > 0) print line
        print "    {"
        matches++
        next
    }
    {print}
    END {if (matches != 1) exit 1}
' "verified/$guard" > "case/$guard"
drop="vec::set_len_on_drop::<vec::set_len_on_drop::SetLenOnDrop<'a> as core::ops::Drop>::drop"
run_case guard-store "$guard" 'fn drop(&mut self)' "$drop"
replace_line "case/$guard" '        *self.len = self.local_len;' ''
run_case guard-omit-store "$guard" 'fn drop(&mut self)' "$drop" 'Cannot prove old == n'
cp "verified/$guard" "case/$guard"

run_refinement --ignore-directives original/lib.rs with-directives/lib.rs > directives.rc 2>&1 || { diagnostic directives.rc; exit 1; }
run_refinement with-directives/lib.rs case/lib.rs > control.rc 2>&1 || { diagnostic control.rc; exit 1; }
require_log control.rc 'No refinement errors found'
printf 'PASS  original and annotated controls: %s\n' "$(tail -1 control.rc)"

reject_edit() {
    local label=$1 target=$2 old=$3 new=$4 reason=$5 log=$1.rc
    cp verified/vec/mod.rs case/vec/mod.rs
    replace_line case/vec/mod.rs "$old" "$new"
    if run_refinement with-directives/lib.rs case/lib.rs > "$log" 2>&1; then
        printf 'Unexpected refinement success: %s\n' "$label" >&2
        return 1
    fi
    [[ $(grep '^Checking function body ' "$log" | tail -1) == "Checking function body $target" ]]
    require_log "$log" "$reason" || { diagnostic "$log"; return 1; }
    printf 'PASS  %s: %s\n' "$label" "$(diagnostic "$log")"
}
reject_edit retain-republish-dropped 'vec::Vec::<T, A>::retain_mut' \
    '        unsafe { g.v.set_len(g.write) };' '        unsafe { g.v.set_len(g.original_len) };' 'are not equal: Symbol'
reject_edit set-len-body 'vec::Vec::<T, A>::set_len' '        self.len = new_len;' '        self.len = 0;' 'are not equal'
