#!/usr/bin/env bash
# Positive baseline, toolchain, snapshot comparisons and temporary directory.
set -euo pipefail
source "$(dirname "$0")/../iter.rs/verify.sh"

mutate() {
    local name=$1 src=$2
    case $name in
        make_slice)
            sed -i "/^impl.* IterMut</,\$ {
                /unsafe fn make_slice</,/^    {/ {
                    s/array_share('b, currentThread, a.pointer, n) \\&\\*\\&$/array_share('b, currentThread, a.pointer, n);/
                    /lifetime_inclusion('b, 'a) == true;/d
                    s/\\.share('b, currentThread, result)/.share('a, currentThread, result)/
                }
            }" "$src/cursors.rs"
            ;;
        as_slice)
            sed -i "/^impl.* IterMut</,\$ {
                /unsafe fn as_slice</,/^    {/ {
                    s/-> \\&'b \\[T\\]/-> \\&'a [T]/
                    s/\\.share('b, currentThread, result)/.share('a, currentThread, result)/
                }
            }" "$src/cursors.rs"
            ;;
        next)
            sed -i '/^impl.* IterMut</,$s/self.ptr = ptr.add(1);/self.ptr = ptr;/' "$src/cursors.rs"
            ;;
        liveness)
            # Remove only the nonzero-span obligation and its token return.
            # The default postcondition still checks the updated cursor.
            sed -i '/^impl.* IterMut</,$ {
                /unsafe fn post_inc_start</,/^    {/ {
                    /align_of::<usize>()/s/ == 0 &\*&$/ == 0;/
                    /if offset \* std::mem::size_of::<T>() != 0 {/,/} else { true };/d
                }
            }' "$src/cursors.rs"
            ;;
        nth_back)
            sed -i '0,/let start = (len - 1 - n)/s/let start = (len - 1 - n)/let start = (len - n)/' "$src/chunks.rs"
            ;;
        refinement)
            sed -i '/impl.*DoubleEndedIterator for ChunksMut</,/^}/s/if n < len {/if n <= len {/' "$src/slice/iter.rs"
            ;;
        projection)
            sed -i '0,/if n < len {/s/if n < len {/if n <= len {/' "$src/chunks.rs"
            ;;
    esac
}

reject_mutation() {
    local name=$1 target=$2 diagnostic=$3
    local src="$TMPDIR_VF/cases/$name" result="$TMPDIR_VF/$name.log" status=0
    check_snapshots
    mkdir -p "$src"
    cp -R verified/. "$src/"
    mutate "$name" "$src"
    if diff -ru verified "$src" >"$TMPDIR_VF/$name.diff"; then
        echo "Mutation $name did not change the proof input" >&2
        exit 1
    else
        [[ $? == 1 ]]
    fi
    if [[ $name == refinement ]]; then
        expand_snapshot "$src" "$TMPDIR_VF/tampered"
        check_refinement tampered >"$result" 2>&1 || status=$?
    elif [[ $name == projection ]]; then
        project_crate "$src" "$TMPDIR_VF/altered"
        check_refinement altered >"$result" 2>&1 || status=$?
    else
        # Compilation errors and verifier crashes are not counterexamples.
        compile -Cpanic=abort --crate-type lib "$proof_arg" --emit=metadata --out-dir "$src" "$src/proof.rs"
        check_contracts "$src" >"$result" 2>&1 || status=$?
    fi
    # Strip only source locations. Require one complete diagnostic.
    local actual
    actual=$(sed -nE '/^ERROR: /p; s/^.*\.rs(spec)?\([0-9, -]+\): (error: .*)$/\2/p' "$result")
    if [[ $status != 1 || $actual != "$diagnostic" ]] || ! grep -Fq "$target" "$result"; then
        echo "Unexpected $name result (exit $status)" >&2
        echo "Expected $diagnostic" >&2
        echo "Received $actual" >&2
        tail -100 "$result" >&2
        exit 1
    fi
    if [[ $name == next ]]; then
        grep -Fq 'assert newPtr.pointer == a.pointer+1;' "$result"
    elif [[ $name == liveness ]]; then
        grep -Fq 'self.ptr = self.ptr.add(offset);' "$result"
    fi
    echo "Rejected $name (exit $status)"
    echo "$actual"
}

# VeriFast prints a constructor and projection for each NonNull copy.
pointer_term() {
    local term='get_vf_core_deps::ptr::NonNull_pointer(a)' i
    for ((i=0; i<$1; i++)); do
        term="get_vf_core_deps::ptr::NonNull_pointer(mk_vf_core_deps::ptr::NonNull($term))"
    done
    printf '%s' "$term"
}

escape="error: No matching heap chunks: [_]share(slice_typeid(T_typeid))(lft_of('a_typeid), currentThread, \$_0)"
for method in make_slice as_slice; do
    reject_mutation "$method" "note: Verifying function 'cursors::IterMut::<'a, T>::$method'" "$escape"
done
reject_mutation next "note: Verifying function 'cursors::IterMut::<'a, T>::next'" \
    "error: Assertion might not hold. (Cannot prove $(pointer_term 5) = ptr_add_($(pointer_term 0), 1, T_typeid).)"
reject_mutation liveness "note: Verifying function 'cursors::IterMut::<'a, T>::post_inc_start'" \
    "error: No matching heap chunks: [_]vf_core_deps::live_alloc<T>(_, $(pointer_term 2), offset)"
reject_mutation nth_back "note: Verifying function 'std::ChunksMut::<'a, T>::nth_back'" \
    'error: Potential arithmetic overflow. (Cannot prove ((len - n) * get_std::ChunksMut_chunk_size(x)) <= 18446744073709551615.)'
# Check both the full snapshot and the connection to the annotated crate.
for input in refinement projection; do
    reject_mutation "$input" "Checking function body <slice::iter::ChunksMut<'_, T> as DoubleEndedIterator>::nth_back" \
        'ERROR: While checking that the command at 1:13 in the original program refines the command at 1:13 in the verified program: BinaryOp: The operators do not match'
done
