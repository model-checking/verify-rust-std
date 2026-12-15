# Sourced by the positive and negative Bash entry points.
export VFVERSION=26.10
export LC_ALL=C
positive=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
alloc_src=$positive/../../../../library/alloc/src
stock_vf=${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-$VFVERSION
nightly=nightly-2026-09-25

annotated_sources=(
    raw_vec/mod.rs
    vec/mod.rs
    vec/set_len_on_drop.rs
)

passthrough_sources=(
    vec/spec_extend_with.rs
    vec/into_iter.rs
    vec/drain.rs
    vec/extract_if.rs
)

check_snapshots() {
    local file
    diff -u <(printf '%s\n' "${annotated_sources[@]}" | sort) \
        <(cd "$positive/original" && find . -type f -print | sed 's|^\./||' | sort)
    diff -u <(printf '%s\n' "${annotated_sources[@]}" | sort) \
        <(cd "$positive/verified" && find . -type f -print | sed 's|^\./||' | sort)
    for file in "${annotated_sources[@]}"; do
        diff -u "$alloc_src/$file" "$positive/original/$file"
    done
}

annotate_stock_method() {
    local file=$1 signature=$2
    cat > stock-spec.tmp
    awk -v signature="$signature" -v specs="stock-spec.tmp" '
        $0 == signature " {" {
            count++; print signature
            while ((getline line < specs) > 0) print line
            match(signature, /^[[:space:]]*/); print substr(signature, 1, RLENGTH) "{"
            next
        }
        {print}
        END {if (count != 1) exit 1}
    ' "$file" > annotated-stock
    rm -f stock-spec.tmp
    mv annotated-stock "$file"
}

stage_vec() {
    local stock=$stock_vf/tests/rust/safe_abstraction/vec/original file stub
    [[ $(head -1 "$stock_vf/bin/VERSION") == "$VFVERSION" ]]
    tmp=$(mktemp -d)
    if [[ ${VF_KEEP_TMP:-0} == 1 ]]; then
        printf 'Staged crates and transcripts: %s\n' "$tmp"
    else
        trap 'rm -rf -- "$tmp"' EXIT
    fi
    cd "$tmp"
    check_snapshots
    cp -R "$stock" original
    while IFS= read -r -d '' file; do
        if grep -q CURRENT_RUSTC_VERSION "$file"; then
            sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$file" > substituted
            cat substituted > "$file"
        fi
    done < <(find original -type f -name '*.rs' -print0)
    for file in "${passthrough_sources[@]}"; do
        mkdir -p "original/${file%/*}"
        cp "$alloc_src/$file" "original/$file"
    done
    cp -R "$positive/original/." original/
    cp -R original with-directives
    cp -R "$positive/with-directives/." with-directives/
    cp -R with-directives verified
    cp -R "$positive/verified/." verified/
    annotate_stock_method verified/collections/mod.rs '    pub const fn kind(&self) -> TryReserveErrorKind' <<'SPEC'
    /*@
    req thread_token(currentThread) &*& exists(?snapshot) &*& if snapshot {
        [?f](*self |-> ?e) &*& <TryReserveError>.own(currentThread, e) &*&
        ens [f](*self |-> e) &*& <TryReserveError>.own(currentThread, e) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    } else {
        [?q]lifetime_token(?k) &*& [_]TryReserveError_share(k, currentThread, self) &*& ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    };
    @*/
    //@ ens true;
    /*@ safety_proof { close exists(false); call(); } @*/
    //@ assume_correct
SPEC
    annotate_stock_method verified/alloc.rs 'pub const fn handle_alloc_error(layout: Layout) -> !' <<'SPEC'
//@ req <std::alloc::Layout>.own(currentThread, layout);
//@ ens false;
//@ assume_correct
SPEC
    stub=$(rustc +"$nightly" --crate-type proc-macro --crate-name safety --print file-names "$positive/safety_stub.rs")
    rustc +"$nightly" --crate-type proc-macro --crate-name safety "$positive/safety_stub.rs" --out-dir .
    rust_args=(--edition=2024 --crate-name=alloc "--extern=safety=$stub" -Cpanic=abort -Awarnings
               '-Zcrate-attr=feature(register_tool)' '-Zcrate-attr=register_tool(lint)')
}

run_vf() {
    local tree=$1
    shift
    "$stock_vf/bin/verifast" -skip_specless_fns -ignore_unwind_paths -allow_dead_code -allow_assume \
        -verbose 1 -rustc_args "${rust_args[*]}" "$@" "$tree/lib.rs"
}

run_refinement() {
    "$stock_vf/bin/refinement-checker" --verbose 1 --rustc-args "${rust_args[*]}" "$@"
}

diagnostic() {
    grep -m1 -E '(: error:|^error|^ERROR:|^Fatal error|: dead code)' "$1" || tail -1 "$1"
}

require_log() {
    local log=$1 entry=$2
    if ! grep -Fq -- "$entry" "$log"; then
        printf 'Missing in %s: %s\n' "$log" "$entry" >&2
        return 1
    fi
}

# Native refinement can accept byte-identical, unannotated functions. Require
# evidence of a body comparison and a successful VeriFast symbolic execution.
require_rust_body() {
    local vf_log=$1 native_log=$2 body=$3 native_name missing=0
    native_name=${body//"'a"/"'_"}
    if [[ $native_name == 'vec::<'* || $native_name == 'raw_vec::<'* ]]; then native_name=${native_name#*::}; fi
    require_log "$vf_log" "Verifying function '$body'" || missing=1
    if ! grep -Fxq "Checking function body $native_name" "$native_log"; then
        printf 'Missing native check: %s\n' "$native_name" >&2
        missing=1
    fi
    (( missing == 0 )) || return 1
    printf 'PASS  body %s\n' "$body"
}

require_inlined_bridge() {
    local log=$1 caller=$2 helper=$3
    if [[ $caller != *::* ]]; then caller="vec::Vec::<T, A>::$caller"; fi
    awk -v caller="Checking function body $caller" \
        -v helper="Entering inlined call of vec::${helper}__VeriFast_wrapper with" '
        /^Checking function body / { checking = ($0 == caller) }
        checking && index($0, helper) { found=1 }
        END { if (!found) {print "Missing " helper " in " caller > "/dev/stderr"; exit 1} }
    ' "$log"
}

require_vec_targets() {
    local vf_log=$1 native_log=$2 method lemma missing=0
    for method in layout_array new_cap handle_error; do
        require_rust_body "$vf_log" "$native_log" "raw_vec::$method" || missing=1
    done
    for method in from_raw_parts_in from_nonnull_in ptr capacity allocator try_reserve grow_one shrink_to_fit; do
        require_rust_body "$vf_log" "$native_log" "raw_vec::RawVec::<T, A>::$method" || missing=1
    done
    for method in allocator current_memory finish_grow grow_amortized try_reserve grow_one shrink_to_fit shrink shrink_unchecked deallocate; do
        require_rust_body "$vf_log" "$native_log" "raw_vec::RawVecInner::<A>::$method" || missing=1
    done
    require_rust_body "$vf_log" "$native_log" 'raw_vec::<raw_vec::RawVec<T, A> as core::ops::Drop>::drop' || missing=1
    for method in from_raw_parts from_parts; do
        require_rust_body "$vf_log" "$native_log" "vec::Vec::<T>::$method" || missing=1
    done
    for method in from_raw_parts_in from_parts_in into_raw_parts_with_allocator allocator len capacity as_ptr as_mut_ptr set_len \
                  truncate clear reserve shrink_to_fit pop \
                  append_elements_unreserved append_elements append retain_mut dedup_by dedup_tail extend_desugared; do
        require_rust_body "$vf_log" "$native_log" "vec::Vec::<T, A>::$method" || missing=1
    done
    require_rust_body "$vf_log" "$native_log" 'vec::<vec::Vec<T, A> as core::ops::Drop>::drop' || missing=1
    for method in new current_len; do
        require_rust_body "$vf_log" "$native_log" "vec::set_len_on_drop::SetLenOnDrop::<'a>::$method" || missing=1
    done
    for lemma in raw_vec::RawVecInner_own_mono raw_vec::RawVec_own_mono vec::Vec_own_mono vec::own_from_fitting_parts; do
        if require_log "$vf_log" "Verifying function '$lemma'"; then
            printf 'PASS  lemma %s\n' "$lemma"
        else
            missing=1
        fi
    done
    (( missing == 0 ))
}

# Audit helpers shared by the positive and negative suites after staging their actual crates.
collect_assumptions() {
    local tree=$1
    find "$tree" -type f -exec awk -v root="$tree/" '
        FNR == 1 { name="" }
        /^[[:space:]]*\/\// && !/^[[:space:]]*\/\/@/ { next }
        match($0, /(^|[[:space:]])(lem|fn)[[:space:]]+[[:alnum:]_]+/) {
            name=substr($0, RSTART, RLENGTH)
            sub(/^.*(lem|fn)[[:space:]]+/, "", name)
        }
        /(^|[^[:alnum:]_:])assume([^[:alnum:]_]|$)/ {
            stmt=$0
            sub(/^[[:space:]]*(\/\/@[[:space:]]*)?/, "", stmt)
            print substr(FILENAME, length(root)+1) "|" name "|" stmt
        }
    ' {} + | sort
}

collect_qualified_calls() {
    local tree=$1
    find "$tree" -type f -exec awk -v root="$tree/" '
        FNR == 1 { if (active) exit 1 }
        {
            if (!active) {
                if (!match($0, /::[[:space:]]*assume([^[:alnum:]_]|$)/)) next
                line=substr($0, RSTART)
                active=1; opened=0; depth=0
            } else {
                line=$0
            }
            print substr(FILENAME, length(root)+1) "|" FNR "|" $0
            for (i=1; i<=length(line); i++) {
                ch=substr(line,i,1)
                if (ch=="(") { opened=1; depth++ }
                if (ch==")" && opened && --depth==0) { active=0; break }
            }
        }
        END {if (active) exit 1}
    ' {} + | sort -t'|' -k1,1 -k2,2n | cut -d'|' -f1,3-
}

audit_assumptions() {
    local original=$1 tree=$2
    collect_assumptions "$tree" > assumptions.actual || return 1
    diff -u - assumptions.actual <<'EQUALITIES' || return 1
raw_vec/mod.rs|cap_upcast_preserves_value|assume(UsizeNoHighBit::as_inner(upcast(c)) == c.as_inner());
raw_vec/mod.rs|finish_grow|assume(take(allocLayout.size(), bytes) == before);
raw_vec/mod.rs|subtype_layout|assume(std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>());
vec/mod.rs|Vec_own_mono|assume(widened.len == v.len);
vec/mod.rs|upcast_prefix|assume(vals__of_u8s_::<T1>(bs, 1) == [some(w)]);
EQUALITIES
    # Bind the byte equality to the successful return pointer of this call.
    awk '
        /let r = self\.alloc\.grow\/\*@::<A, .a>@\*\/\(ptr, old_layout, new_layout\);/ { state=1; next }
        state==1 && /^[[:space:]]*\/\*@$/ { next }
        state==1 && /^[[:space:]]*match r \{$/ { state=2; next }
        state==2 && /^[[:space:]]*Result::Ok\(p\) => \{$/ { state=3; next }
        state==3 && /assert array_at_lft_\(alloc_id.lft, p.as_ptr\(\) as \*u8, \?new_size, \?bytes\);/ { state=4; next }
        state==4 && /assume\(take\(allocLayout.size\(\), bytes\) == before\);/ { matched++; state=0; next }
        state { exit 1 }
        END { if (matched != 1) exit 1 }
    ' "$tree/raw_vec/mod.rs" || return 1
    collect_qualified_calls "$original" > qualified.original || return 1
    collect_qualified_calls "$tree" > qualified.verified || return 1
    diff -u qualified.original qualified.verified || return 1
    # Keep a partial match across line breaks across suite files and staged sources.
    find "$positive/.." "$tree" -type f -exec awk '
        FNR == 1 { carry="" }
        {
            line=carry " " $0
            if (line ~ /assume[[:space:]]*\([[:space:]]*false/) {
                print FILENAME ":" FNR ": forbidden false assumption" > "/dev/stderr"
                bad=1
            }
            if (line ~ /assume[[:space:]]*\([[:space:]]*$/) carry="assume("
            else if (line ~ /assume[[:space:]]*$/) carry="assume"
            else carry=""
        }
        END { if (bad) exit 1 }
    ' {} + || return 1
    [[ -z $(find "$positive/.." "$tree" -type f -name '*.py' -print -quit) ]]
}

audit_wrappers() {
    local tree=$1
    find "$tree" -type f -exec awk -v root="$tree/" '
        function reject() {
            printf "%s:%d: unexpected proof marker or wrapper body\n", FILENAME, FNR > "/dev/stderr"
            bad=1
        }
        FNR==1 { if (wrapper || block_after_marker) reject(); decl=""; ghost=0; marked=0; wrapper=0; header=0; block_after_marker=0 }
        {
            path=substr(FILENAME,length(root)+1)
            line=$0; sub(/^[[:space:]]+/, "", line); sub(/[[:space:]]+$/, "", line)
        }
        /assume_correct/ {
            if (line != "//@ assume_correct" || !header || marked) reject()
            marked=1
            if (!wrapper) {
                print path "|" decl "|trusted support"
                if (!((path=="collections/mod.rs" && decl=="kind") || (path=="alloc.rs" && decl=="handle_alloc_error"))) reject()
            }
            block_after_marker=1
            next
        }
        block_after_marker {
            if (line != "{") reject()
            block_after_marker=0
        }
        /^[[:space:]]*\/\*@/ { if (!/@\*\//) ghost=1; next }
        ghost { if (/@\*\//) ghost=0; next }
        /^[[:space:]]*\/\// { next }
        match(line, /(^|[[:space:]])fn[[:space:]]+[[:alnum:]_]+/) {
            if (wrapper) reject()
            decl=substr(line, RSTART, RLENGTH); sub(/^.*fn[[:space:]]+/, "", decl)
            header=1; marked=0
            if (decl ~ /__VeriFast_wrapper$/) {
                if ($0 !~ /^(const )?(unsafe )?fn /) reject()
                wrapper=1; op=""
            }
        }
        wrapper==2 {
            if (decl=="drop_in_place_slice__VeriFast_wrapper" && line=="#![rustc_const_unstable(feature = \"const_heap\", issue = \"79597\")]") next
            if (line=="}") {
                if (op=="") reject()
                print path "|" decl "|" (marked ? "trusted" : "checked") "|" op
                wrapper=0; header=0; next
            }
            if (op!="" || line=="" || line ~ /;/) reject()
            op=line; next
        }
        header && line ~ /\{/ {
            if (wrapper) {
                if (line!="{") reject()
                wrapper=2
            }
            header=0
        }
        END { if (wrapper || block_after_marker || bad) exit 1 }
    ' {} + | sort > wrappers.actual || return 1
    diff -u - wrappers.actual <<'WRAPPERS' || return 1
alloc.rs|handle_alloc_error|trusted support
collections/mod.rs|kind|trusted support
vec/mod.rs|apply_filter__VeriFast_wrapper|trusted|<F as FnMut<(&mut T,)>>::call_mut(callback, (elem,))
vec/mod.rs|drop_in_place_slice__VeriFast_wrapper|trusted|unsafe { s.drop_in_place() }
vec/mod.rs|forget_guard__VeriFast_wrapper|trusted|mem::forget(guard)
vec/mod.rs|raw_vec_reserve__VeriFast_wrapper|trusted|buf.reserve(len, additional)
vec/mod.rs|same_bucket__VeriFast_wrapper|trusted|<F as FnMut<(&mut T, &mut T)>>::call_mut(callback, (left, right))
vec/mod.rs|saturating_add_one__VeriFast_wrapper|trusted|n.saturating_add(1)
vec/mod.rs|size_hint_lower__VeriFast_wrapper|trusted|it.size_hint().0
vec/mod.rs|unlikely__VeriFast_wrapper|trusted|hint::unlikely(value)
vec/mod.rs|vec_as_mut_slice_raw__VeriFast_wrapper|trusted|v.as_mut_slice()
vec/mod.rs|vec_as_slice_raw__VeriFast_wrapper|trusted|v.as_slice()
vec/mod.rs|vec_get_unchecked_mut__VeriFast_wrapper|trusted|unsafe { v.get_unchecked_mut(index) }
WRAPPERS
    # Keep the reserve bridge tied to the contract on the checked fallible body.
    awk '
        /^    pub\(crate\) fn try_reserve\($/ { method=1 }
        method && /Result::Ok\(u\) =>/ { ok=1; next }
        ok && /Result::Err\(e\) =>/ { method=0; ok=0 }
        ok { sub(/^[[:space:]]+/, ""); print }
    ' "$tree/raw_vec/mod.rs" > try-reserve-ok.actual || return 1
    diff -u - try-reserve-ok.actual <<'RESERVE_OK' || return 1
RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, ?values1) &*&
capacity0 <= capacity1 &*& take(capacity0, values1) == values0 &*&
len > capacity0 || len + additional <= capacity1,
RESERVE_OK
    # Scope each trusted call to its actual caller and constrain the forgotten value.
    # An inline ghost annotation can precede a Rust call on the same line.
    find "$tree" -type f -exec awk -v root="$tree/" '
        FNR == 1 { caller=""; spec=0 }
        /__VeriFast_wrapper/ && !/^(const )?(unsafe )?fn / {
            op=$0; sub(/^[[:space:]]+/, "", op)
            print substr(FILENAME,length(root)+1) "|" caller "|" op
        }
        /^[[:space:]]*\/\*@/ { if (!/@\*\//) spec=1; next }
        spec { if (/@\*\//) spec=0; next }
        /^    pub fn retain_mut</ { caller="retain_mut" }
        /^    pub fn dedup_by</ { caller="dedup_by" }
        /^    unsafe fn dedup_tail</ { caller="dedup_tail" }
        /^    pub fn append\(/ { caller="append" }
        /^    pub fn clear\(/ { caller="clear" }
        /^    pub fn reserve\(/ { caller="reserve" }
        /^    fn extend_desugared</ { caller="extend_desugared" }
        /^    fn drop\(&mut self\) \/\/ Verify the Vec destructor/ { caller="drop" }
        /^    }$/ { caller="" }
    ' {} + | sort > wrapper-calls.actual || return 1
    diff -u - wrapper-calls.actual <<'CALLS' || return 1
vec/mod.rs|append|let slice = vec_as_slice_raw__VeriFast_wrapper(other);
vec/mod.rs|clear|let elems: *mut [T] = unsafe { vec_as_mut_slice_raw__VeriFast_wrapper(self) };
vec/mod.rs|dedup_by|same_bucket__VeriFast_wrapper(callback, left, right)
vec/mod.rs|dedup_tail|forget_guard__VeriFast_wrapper(gap);
vec/mod.rs|dedup_tail|let found_duplicate = same_bucket__VeriFast_wrapper(callback, left, right);
vec/mod.rs|drop|let result = drop_in_place_slice__VeriFast_wrapper(s);
vec/mod.rs|extend_desugared|let lower = unsafe { size_hint_lower__VeriFast_wrapper(&iterator) };
vec/mod.rs|extend_desugared|self.reserve(saturating_add_one__VeriFast_wrapper(lower));
vec/mod.rs|reserve|unsafe { raw_vec_reserve__VeriFast_wrapper(&mut self.buf, self.len, additional) };
vec/mod.rs|retain_mut|if unlikely__VeriFast_wrapper(!keep) {
vec/mod.rs|retain_mut|let cur = unsafe { vec_get_unchecked_mut__VeriFast_wrapper(self, read) };
vec/mod.rs|retain_mut|unsafe { apply_filter__VeriFast_wrapper(callback, elem) }
vec/mod.rs|retain_mut|unsafe { apply_filter__VeriFast_wrapper(callback, elem) }
vec/mod.rs|retain_mut|unsafe { forget_guard__VeriFast_wrapper(g) };
CALLS
    # Inlining checks the Rust operation. Pin the proposition trusted by VeriFast too.
    sed -n -E '/^(const )?(unsafe )?fn [[:alnum:]_]+__VeriFast_wrapper[<(]/,/^}/p' "$tree/vec/mod.rs" > bridge-contracts.actual || return 1
    diff -u - bridge-contracts.actual <<'BRIDGE'
unsafe fn size_hint_lower__VeriFast_wrapper<I: Iterator>(it: &I) -> usize
//@ req thread_token(?t) &*& [_](<I>.share)(?k, t, it) &*& [?f]lifetime_token(k);
//@ ens thread_token(t) &*& [f]lifetime_token(k) &*& 0 <= result &*& result <= usize::MAX;
//@ assume_correct
{
    it.size_hint().0
}
fn saturating_add_one__VeriFast_wrapper(n: usize) -> usize
//@ req n <= usize::MAX;
//@ ens result == if n == usize::MAX { n } else { n + 1 };
//@ assume_correct
{
    n.saturating_add(1)
}
unsafe fn raw_vec_reserve__VeriFast_wrapper<T, A: Allocator>(buf: &mut RawVec<T, A>, len: usize, additional: usize)
/*@
req thread_token(?t) &*& t == currentThread &*& *buf |-> ?before &*& raw_vec::RawVec(t, before, ?id, ?p0, ?cap0) &*&
    array_at_lft_(id.lft, p0, cap0, ?slots0);
@*/
/*@
ens thread_token(t) &*& *buf |-> ?after &*& raw_vec::RawVec(t, after, id, ?p1, ?cap1) &*&
    array_at_lft_(id.lft, p1, cap1, ?slots1) &*& cap0 <= cap1 &*& take(cap0, slots1) == slots0 &*&
    (len > cap0 || len + additional <= cap1);
@*/
//@ assume_correct
{
    buf.reserve(len, additional)
}
unsafe fn apply_filter__VeriFast_wrapper<T, F: FnMut(&mut T) -> bool>(callback: &mut F, elem: &mut T) -> bool
/*@
req thread_token(currentThread) &*& *callback |-> ?f0 &*& <F>.own(currentThread, f0) &*&
    *elem |-> ?x0 &*& <T>.own(currentThread, x0);
@*/
/*@
ens thread_token(currentThread) &*& *callback |-> ?f1 &*& <F>.own(currentThread, f1) &*&
    *elem |-> ?x1 &*& <T>.own(currentThread, x1);
@*/
//@ assume_correct
{
    <F as FnMut<(&mut T,)>>::call_mut(callback, (elem,))
}
unsafe fn vec_get_unchecked_mut__VeriFast_wrapper<'a, T, A: Allocator>(v: &'a mut Vec<T, A>, index: usize) -> &'a mut T
//@ req *v |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*& index < w.len;
//@ ens *v |-> w &*& Vec_own::<T, A>(currentThread, w) &*& result == w.buf.inner.ptr.as_ptr() as *T + index;
//@ assume_correct
{
    unsafe { v.get_unchecked_mut(index) }
}
fn unlikely__VeriFast_wrapper(value: bool) -> bool
//@ req true;
//@ ens result == value;
//@ assume_correct
{
    hint::unlikely(value)
}
unsafe fn forget_guard__VeriFast_wrapper<G>(guard: G)
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
//@ assume_correct
{
    mem::forget(guard)
}
unsafe fn same_bucket__VeriFast_wrapper<T, F: FnMut(&mut T, &mut T) -> bool>(callback: &mut F, left: &mut T, right: &mut T) -> bool
/*@
req thread_token(currentThread) &*& *callback |-> ?f0 &*& <F>.own(currentThread, f0) &*&
    *left |-> ?x &*& <T>.own(currentThread, x) &*& *right |-> ?y &*& <T>.own(currentThread, y);
@*/
/*@
ens thread_token(currentThread) &*& *callback |-> ?f1 &*& <F>.own(currentThread, f1) &*&
    callback_cell(currentThread, left, ?x1) &*& callback_cell(currentThread, right, ?y1);
@*/
//@ assume_correct
{
    <F as FnMut<(&mut T, &mut T)>>::call_mut(callback, (left, right))
}
const unsafe fn drop_in_place_slice__VeriFast_wrapper<T: [const] Destruct>(s: *mut [T])
//@ req thread_token(?t) &*& *s |-> ?v &*& <[T]>.own(t, v);
//@ ens thread_token(t) &*& *s |-> _;
//@ assume_correct
{
    #![rustc_const_unstable(feature = "const_heap", issue = "79597")]
    unsafe { s.drop_in_place() }
}
unsafe fn vec_as_slice_raw__VeriFast_wrapper<T, A: Allocator>(v: &Vec<T, A>) -> *const [T]
//@ req [?f](*v |-> ?w) &*& Vec_own::<T, A>(currentThread, w);
//@ ens [f](*v |-> w) &*& Vec_own::<T, A>(currentThread, w) &*& result as *T == w.buf.inner.ptr.as_ptr() as *T &*& result.len() == w.len;
//@ assume_correct
{
    v.as_slice()
}
unsafe fn vec_as_mut_slice_raw__VeriFast_wrapper<T, A: Allocator>(v: &mut Vec<T, A>) -> *mut [T]
//@ req *v |-> ?w &*& Vec_own::<T, A>(currentThread, w);
//@ ens *v |-> w &*& Vec_own::<T, A>(currentThread, w) &*& result as *T == w.buf.inner.ptr.as_ptr() as *T &*& result.len() == w.len;
//@ assume_correct
{
    v.as_mut_slice()
}
BRIDGE
    sed -n -E '/^    pub const fn kind\(&self\) -> TryReserveErrorKind/,/^    }$/p' "$tree/collections/mod.rs" > support-contracts.actual || return 1
    sed -n -E '/^pub const fn handle_alloc_error\(/,/^}$/p' "$tree/alloc.rs" >> support-contracts.actual || return 1
    diff -u - support-contracts.actual <<'SUPPORT'
    pub const fn kind(&self) -> TryReserveErrorKind
    /*@
    req thread_token(currentThread) &*& exists(?snapshot) &*& if snapshot {
        [?f](*self |-> ?e) &*& <TryReserveError>.own(currentThread, e) &*&
        ens [f](*self |-> e) &*& <TryReserveError>.own(currentThread, e) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    } else {
        [?q]lifetime_token(?k) &*& [_]TryReserveError_share(k, currentThread, self) &*& ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    };
    @*/
    //@ ens true;
    /*@ safety_proof { close exists(false); call(); } @*/
    //@ assume_correct
    {
        self.kind.clone()
    }
pub const fn handle_alloc_error(layout: Layout) -> !
//@ req <std::alloc::Layout>.own(currentThread, layout);
//@ ens false;
//@ assume_correct
{
    const fn ct_error(_: Layout) -> ! {
        panic!("allocation failed");
    }

    #[inline]
    fn rt_error(layout: Layout) -> ! {
        // SAFETY: Safe to call; we control this function.
        unsafe {
            __rust_alloc_error_handler(layout.size(), layout.align());
        }
    }

    #[cfg(not(panic = "immediate-abort"))]
    {
        core::intrinsics::const_eval_select((layout,), ct_error, rt_error)
    }

    #[cfg(panic = "immediate-abort")]
    ct_error(layout)
}
SUPPORT
}
