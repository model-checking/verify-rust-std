#!/bin/bash

set -e -x

cd "$(dirname "$0")"
export PATH=`pwd`:$PATH

patch_proof() {
  if ! git diff --quiet .; then
    echo "Directory not clean. Please stash changes and try again"
  else
    bash update.sh && bash verify.sh || git restore .
  fi
}

pushd alloc/collections/linked_list.rs
  patch_proof
popd
pushd alloc/collections/linked_list.rs-negative
  patch_proof
popd
pushd alloc/raw_vec/mod.rs
  patch_proof
popd

smallsort_clean() {
  git diff --quiet -- "$@" && git diff --cached --quiet -- "$@"
}

smallsort_snapshot() (
  set +x
  set -o pipefail
  local path mode digest
  # NUL-terminated fields preserve newlines in paths and link targets.
  find "$@" \( -type f -o -type l \) -print0 | LC_ALL=C sort -z |
    while IFS= read -r -d '' path; do
      mode=$(stat -c '%a' -- "$path") || exit 1
      if [[ -L "$path" ]]; then
        printf '%s\0' "$path" link "$mode" && readlink -z -- "$path" || exit 1
      elif [[ -f "$path" ]]; then
        digest=$(sha256sum < "$path") || exit 1
        printf '%s\0' "$path" file "$mode" "${digest%% *}" || exit 1
      else
        exit 1
      fi
    done
)

smallsort_inode() {
  stat -c '%d:%i' -- "$1" 2>/dev/null
}

# Run publication in the script process so its signal traps handle interruptions.
patch_smallsort() {
  local positive=core/slice/sort/shared/smallsort.rs
  local negative=$positive-negative
  local upstream=library/core/src/slice/sort/shared/smallsort.rs
  local STAGE_DIR proof_stage path
  local -a pending=() attempted=()
  if ! exec 9< "$PWD/patch-verifast-proofs.sh" || ! flock 9; then
    printf 'Warning: could not acquire SmallSort update lock.\n' >&2
    exit 0
  fi
  if ! smallsort_clean "$positive" "$negative"; then
    echo "Directory not clean. Please stash changes and try again"
    exit 0
  fi

  if ! STAGE_DIR=$(mktemp -d -- "$PWD/.smallsort-update.XXXXXX"); then
    printf 'Warning: could not create a staging directory for SmallSort proofs.\n' >&2
    exit 0
  fi
  proof_stage="$STAGE_DIR/verifast-proofs"

  cleanup_smallsort() {
    local status=$? path backup published rollback_failed=0
    trap '' HUP INT TERM
    for path in "${attempted[@]}"; do
      # An interrupted rename leaves either the staged file or the published file.
      if [[ -e "$proof_stage/$path" ]]; then
        continue
      fi
      published="$STAGE_DIR/published/$path"
      if [[ ! -e "$published" && ! -L "$published" ]] ||
          [[ $(smallsort_inode "$path") != $(smallsort_inode "$published") ]]; then
        rollback_failed=1
        continue
      fi
      backup="$STAGE_DIR/backup/$path"
      if [[ -e "$backup" || -L "$backup" ]]; then
        mv -fT -- "$backup" "$path" || rollback_failed=1
      else
        rm -f -- "$path" || rollback_failed=1
      fi
    done
    if (( rollback_failed )); then
      printf 'Warning: SmallSort rollback failed. Backups are in %s/backup.\n' "$STAGE_DIR" >&2
      exit 1
    fi
    rm -rf -- "$STAGE_DIR"
    exit "$status"
  }
  trap cleanup_smallsort EXIT
  trap 'exit 129' HUP
  trap 'exit 143' TERM
  trap 'exit 130' INT

  if ! smallsort_snapshot "$positive" "$negative" > "$STAGE_DIR/snapshot.before"; then
    printf 'Warning: could not snapshot the SmallSort proof files before staging.\n' >&2
    exit 0
  fi

  if ! (
    mkdir -p -- "$proof_stage/${positive%/*}" "$STAGE_DIR/${upstream%/*}" &&
    cp -- "../$upstream" "$STAGE_DIR/$upstream" &&
    cp -- setup-verifast-home "$proof_stage/" &&
    cp -R -- "$positive" "$negative" "$proof_stage/${positive%/*}/" &&
    bash "$proof_stage/$positive/update.sh" &&
    bash "$proof_stage/$negative/update.sh" &&
    bash "$proof_stage/$positive/verify.sh" &&
    bash "$proof_stage/$negative/verify.sh"
  ); then
    printf 'Warning: staged SmallSort proof update or verification failed. Manual proof updates may be needed.\n' >&2
    exit 0
  fi

  if ! cmp -s -- "../$upstream" "$STAGE_DIR/$upstream"; then
    printf 'Warning: the upstream SmallSort source changed during verification. Retry the proof update.\n' >&2
    exit 0
  fi

  # Publish the upstream snapshot after its derived proof files.
  for path in "$positive/with-directives.patch" \
      "$positive"/{native-directives,with-directives,verified/default_impls,verified/specialized_impls}/smallsort.rs \
      "$negative"/cases/N{01..12}.patch "$positive/original/smallsort.rs"; do
    if cmp -s -- "$proof_stage/$path" "$path"; then
      continue
    fi
    if [[ ! -f "$proof_stage/$path" || -L "$proof_stage/$path" ]]; then
      printf 'Warning: missing staged SmallSort proof file %s.\n' "$path" >&2
      exit 1
    fi
    if [[ -e "$path" || -L "$path" ]]; then
      # A hard link retains the original inode and metadata across publication.
      if ! mkdir -p -- "$STAGE_DIR/backup/${path%/*}" ||
          ! ln -P -- "$path" "$STAGE_DIR/backup/$path"; then
        printf 'Warning: could not back up SmallSort proof file %s.\n' "$path" >&2
        exit 1
      fi
    fi
    if ! mkdir -p -- "$STAGE_DIR/published/${path%/*}" ||
        ! ln -P -- "$proof_stage/$path" "$STAGE_DIR/published/$path"; then
      printf 'Warning: could not record staged SmallSort proof file %s.\n' "$path" >&2
      exit 1
    fi
    pending+=("$path")
  done

  if ! smallsort_snapshot "$positive" "$negative" > "$STAGE_DIR/snapshot.now" ||
      ! cmp -s -- "$STAGE_DIR/snapshot.before" "$STAGE_DIR/snapshot.now" ||
      ! smallsort_clean "$positive" "$negative"; then
    printf 'Warning: SmallSort proof files changed during staging. Retry the proof update.\n' >&2
    exit 0
  fi

  for path in "${pending[@]}"; do
    if [[ -e "$STAGE_DIR/backup/$path" || -L "$STAGE_DIR/backup/$path" ]]; then
      if [[ $(smallsort_inode "$path") != $(smallsort_inode "$STAGE_DIR/backup/$path") ]]; then
        printf 'Warning: SmallSort proof file %s changed concurrently. Rolling back publication.\n' "$path" >&2
        exit 1
      fi
    elif [[ -e "$path" || -L "$path" ]]; then
      printf 'Warning: SmallSort proof file %s appeared concurrently. Rolling back publication.\n' "$path" >&2
      exit 1
    fi
    attempted+=("$path")
    if ! mv -fT -- "$proof_stage/$path" "$path"; then
      printf 'Warning: could not publish SmallSort proof file %s. Rolling back publication.\n' "$path" >&2
      exit 1
    fi
  done
  attempted=()
  exit 0
}

patch_smallsort
