#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
upstream=../../../../../../library/core/src/slice/sort/shared/smallsort.rs
STAGE_DIR=$(mktemp -d -- "$PWD/.update.XXXXXX")
trap 'rm -rf -- "$STAGE_DIR"' EXIT
trap 'exit 143' TERM
trap 'exit 130' INT

verify_module_start() {
    awk '
        previous2 == "#[cfg(kani)]" && previous ~ /^#\[unstable\(feature = "kani",/ && $0 == "mod verify {" {
            print NR - 2
            count++
        }
        { previous2 = previous; previous = $0 }
        END { if (count != 1) exit 1 }
    ' "$1"
}

mkdir -- "$STAGE_DIR"/{original,native-directives,with-directives}
cp -- "$upstream" "$STAGE_DIR/original/smallsort.rs"
new_start=$(verify_module_start "$STAGE_DIR/original/smallsort.rs")
old_start=$(verify_module_start original/smallsort.rs)
head -n "$((old_start - 1))" original/smallsort.rs > "$STAGE_DIR/previous"
head -n "$((new_start - 1))" "$STAGE_DIR/original/smallsort.rs" > "$STAGE_DIR/production"
tail -n "+$new_start" "$STAGE_DIR/original/smallsort.rs" > "$STAGE_DIR/verify-module"

# Recreate the two source mirrors from their checked-in transformations.
awk '
    /^        let v_b_swap_tmp = ManuallyDrop::new\(ptr::read\(v_b_swap\)\);$/ {
        sub("let ", "let /*@~mut@*/ ")
        swap++
    }
    /^        let tmp = ManuallyDrop::new\(tail.read\(\)\);$/ {
        sub("let ", "let /*@~mut@*/ ")
        insert++
    }
    { print }
    END { if (swap != 1 || insert != 1) exit 1 }
' "$STAGE_DIR/production" > "$STAGE_DIR/native-directives/smallsort.rs"
cat "$STAGE_DIR/verify-module" >> "$STAGE_DIR/native-directives/smallsort.rs"
cp -- "$STAGE_DIR/native-directives/smallsort.rs" "$STAGE_DIR/with-directives/"
patch --batch --forward --fuzz=0 --no-backup-if-mismatch \
    -d "$STAGE_DIR/with-directives" -p1 < with-directives.patch

status=0
diff -u --label a/smallsort.rs --label b/smallsort.rs "$STAGE_DIR/previous" "$STAGE_DIR/production" \
    > "$STAGE_DIR/upstream.patch" || status=$?
test "$status" -le 1
for unit in verified/default_impls verified/specialized_impls; do
    mkdir -p -- "$STAGE_DIR/$unit"
    start=$(verify_module_start "$unit/smallsort.rs")
    head -n "$((start - 1))" "$unit/smallsort.rs" > "$STAGE_DIR/$unit/smallsort.rs"
    if [[ -s "$STAGE_DIR/upstream.patch" ]]; then
        # An interrupted publication can leave a whole file already updated.
        if patch --dry-run --batch --forward --fuzz=0 -d "$STAGE_DIR/$unit" -p1 < "$STAGE_DIR/upstream.patch" >/dev/null; then
            patch --batch --forward --fuzz=0 --no-backup-if-mismatch \
                -d "$STAGE_DIR/$unit" -p1 < "$STAGE_DIR/upstream.patch"
        elif ! patch --dry-run --batch --reverse --fuzz=0 -d "$STAGE_DIR/$unit" -p1 < "$STAGE_DIR/upstream.patch" >/dev/null; then
            printf 'Upstream changes conflict with %s/smallsort.rs\n' "$unit" >&2
            exit 1
        fi
    fi
    cat "$STAGE_DIR/verify-module" >> "$STAGE_DIR/$unit/smallsort.rs"
done

status=0
diff -u --label a/smallsort.rs --label b/smallsort.rs \
    "$STAGE_DIR/native-directives/smallsort.rs" "$STAGE_DIR/with-directives/smallsort.rs" \
    > "$STAGE_DIR/with-directives.patch" || status=$?
test "$status" -eq 1

cmp -- "$upstream" "$STAGE_DIR/original/smallsort.rs"
for path in with-directives.patch native-directives/smallsort.rs with-directives/smallsort.rs \
    verified/{default_impls,specialized_impls}/smallsort.rs original/smallsort.rs; do
    if ! cmp -s -- "$STAGE_DIR/$path" "$path"; then
        mv -f -- "$STAGE_DIR/$path" "$path"
    fi
done
