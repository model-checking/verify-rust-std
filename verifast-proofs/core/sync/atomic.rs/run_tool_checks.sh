#!/bin/sh
set -eu
proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
verifier=${1:?verifier executable required}
refinement=${2:?refinement-checker executable required}
tests="$proof_dir/tool-tests"
logs="$proof_dir/check-logs"
mkdir -p "$logs"
for case_name in const_type shared_wrapper structured; do
    "$refinement" "$tests/${case_name}_original.rs" "$tests/${case_name}_verified.rs" > "$logs/tool-$case_name-positive.log" 2>&1
done
for case_name in const_type shared_wrapper; do
    if "$refinement" "$tests/${case_name}_original.rs" "$tests/${case_name}_bad.rs" > "$logs/tool-$case_name-negative.log" 2>&1; then
        echo "ERROR: invalid $case_name refinement was accepted." >&2
        exit 1
    fi
done
grep -Eq 'const-argument type clauses have different types' "$logs/tool-const_type-negative.log"
grep -Eq 'return values.*are not equal' "$logs/tool-shared_wrapper-negative.log"
for mutation in order volatile; do
    if "$refinement" "$tests/structured_original.rs" "$tests/structured_bad_$mutation.rs" > "$logs/tool-structured-$mutation.log" 2>&1; then
        echo "ERROR: changed intrinsic $mutation was accepted." >&2
        exit 1
    fi
    grep -Eq 'not equal|mismatch|different|cannot be unified' "$logs/tool-structured-$mutation.log"
done
"$verifier" -skip_specless_fns "$tests/projection_sized.rs" > "$logs/tool-sized-positive.log" 2>&1
if "$verifier" -skip_specless_fns "$tests/projection_sized_bad.rs" > "$logs/tool-sized-negative.log" 2>&1; then
    echo 'ERROR: the false Sized projection result was accepted.' >&2
    exit 1
fi
grep -Eq 'Cannot prove condition' "$logs/tool-sized-negative.log"
if "$verifier" -skip_specless_fns "$tests/projection_unsized.rs" > "$logs/tool-unsized.log" 2>&1; then
    echo 'ERROR: an unsupported unsized projection was silently accepted.' >&2
    exit 1
fi
grep -Eq 'sizedness_of_type: TODO: projection types' "$logs/tool-unsized.log"
"$verifier" -skip_specless_fns "$tests/ghost_type_infer.rs" > "$logs/tool-ghost-positive.log" 2>&1
if "$verifier" -skip_specless_fns "$tests/ghost_type_wrong.rs" > "$logs/tool-ghost-negative.log" 2>&1; then
    echo 'ERROR: the incorrect explicit ghost type was accepted.' >&2
    exit 1
fi
grep -Eq 'Type mismatch|type mismatch' "$logs/tool-ghost-negative.log"
echo 'Verifier repair regressions passed.'
