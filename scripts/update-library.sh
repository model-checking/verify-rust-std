#!/usr/bin/env bash
# Update library/ to a newer Rust beta or stable release.
#
# 1. Read the current pin from rust-toolchain.toml (nightly-DATE, beta-DATE or
#    1.N.P) and look up its upstream commit on static.rust-lang.org.
# 2. Pick the target: the newest beta or stable build that is newer than the
#    current pin. While we are on a nightly or beta of 1.N, newer 1.N betas and
#    any newer stable are accepted; once on stable, only newer stable releases.
#    Never go backwards. `--target PIN` overrides the choice.
# 3. Apply upstream's library/ change (base -> target) to HEAD as a three-way
#    merge, so our contracts and harnesses are kept: build commit A (HEAD with
#    library/ = base) and commit B (A with library/ = target), then cherry-pick
#    B. Conflicts are committed with markers and reported.
# 4. Update the pin in rust-toolchain.toml and patch the VeriFast proof copies.
#
# Usage:
#   scripts/update-library.sh [--dry-run] [--target PIN] [--skip-verifast]
#                             [--pr-body FILE]
#
# Results are printed as key=value lines and, in GitHub Actions, also written
# to $GITHUB_OUTPUT.

set -euo pipefail

DIST=https://static.rust-lang.org/dist
RUST_REPO=https://github.com/rust-lang/rust.git

dry_run=no
skip_verifast=no
target_override=""
pr_body=""

usage() {
  sed -n '2,21p' "$0" | sed 's/^# \{0,1\}//'
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run) dry_run=yes; shift ;;
    --skip-verifast) skip_verifast=yes; shift ;;
    --target) target_override=$2; shift 2 ;;
    --pr-body) pr_body=$2; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done

cd "$(git rev-parse --show-toplevel)"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

output() {
  echo "$1=$2"
  if [[ -n "${GITHUB_OUTPUT:-}" ]]; then
    echo "$1=$2" >> "$GITHUB_OUTPUT"
  fi
}

die() {
  echo "error: $*" >&2
  exit 1
}

# Download a channel manifest to a file. Fails if it doesn't exist.
fetch_manifest() { # url file
  curl -fsSL --retry 3 -o "$2" "$1" || die "cannot download $1"
}

# Print a key of the [pkg.rust] table of a downloaded manifest.
pkg_rust() { # file key
  awk -v key="$2" '
    /^\[/ { in_rust = ($0 == "[pkg.rust]") }
    in_rust && $1 == key { sub(/^[^=]*= *"/, ""); sub(/".*$/, ""); print; exit }
  ' "$1"
}

# Print the top-level date of a downloaded manifest.
manifest_date() { # file
  awk -F'"' '/^date = /{ print $2; exit }' "$1"
}

# "1.102.0-beta.3 (6e31388c6 2026-12-12)" -> fixed-width key for comparison.
# nightly < beta.1 < beta.2 < ... < stable, for the same 1.N.P.
version_key() { # version
  local v=${1%% *} core pre=""
  core=${v%%-*}
  if [[ $v == *-* ]]; then pre=${v#*-}; fi
  local maj min pat rank
  IFS=. read -r maj min pat <<< "$core"
  case "$pre" in
    "") rank=999999 ;;
    nightly) rank=0 ;;
    beta) rank=1 ;;
    beta.*) rank=$(( ${pre#beta.} + 1 )) ;;
    *) die "unknown version format: $1" ;;
  esac
  printf '%03d%05d%05d%06d\n' "$maj" "$min" "$pat" "$rank"
}

version_kind() { # version -> nightly | beta | stable
  local v=${1%% *}
  case "$v" in
    *-nightly) echo nightly ;;
    *-beta*) echo beta ;;
    *) echo stable ;;
  esac
}

version_minor() { # version -> "1.102"
  local v=${1%% *}
  v=${v%%-*}
  echo "${v%.*}"
}

# Resolve a pin to "version<TAB>commit" using static.rust-lang.org.
resolve_pin() { # pin
  local pin=$1 url
  case "$pin" in
    nightly-????-??-??) url="$DIST/${pin#nightly-}/channel-rust-nightly.toml" ;;
    beta-????-??-??) url="$DIST/${pin#beta-}/channel-rust-beta.toml" ;;
    [0-9]*.[0-9]*.[0-9]*) url="$DIST/channel-rust-$pin.toml" ;;
    *) die "unsupported toolchain pin: $pin" ;;
  esac
  fetch_manifest "$url" "$tmp/pin.toml"
  printf '%s\t%s\n' "$(pkg_rust "$tmp/pin.toml" version)" "$(pkg_rust "$tmp/pin.toml" git_commit_hash)"
}

# --- Current pin --------------------------------------------------------------

current_pin=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
[[ -n "$current_pin" ]] || die "no channel in rust-toolchain.toml"
IFS=$'\t' read -r current_version current_commit <<< "$(resolve_pin "$current_pin")"
[[ -n "$current_commit" ]] || die "cannot resolve $current_pin"
current_key=$(version_key "$current_version")
current_kind=$(version_kind "$current_version")
echo "current: $current_pin = $current_version (rust-lang/rust@$current_commit)"

# --- Target -------------------------------------------------------------------

target_pin=""
target_version=""
target_commit=""

if [[ -n "$target_override" ]]; then
  target_pin=$target_override
  IFS=$'\t' read -r target_version target_commit <<< "$(resolve_pin "$target_pin")"
  [[ -n "$target_commit" ]] || die "cannot resolve $target_pin"
else
  best_key=$current_key
  for channel in stable beta; do
    fetch_manifest "$DIST/channel-rust-$channel.toml" "$tmp/$channel.toml"
    version=$(pkg_rust "$tmp/$channel.toml" version)
    commit=$(pkg_rust "$tmp/$channel.toml" git_commit_hash)
    key=$(version_key "$version")
    if [[ "$commit" == "$current_commit" ]]; then
      echo "skip $channel: $version is the current pin"
      continue
    fi
    if [[ ! "$key" > "$current_key" ]]; then
      echo "skip $channel: $version is not newer than $current_version"
      continue
    fi
    if [[ $channel == beta ]]; then
      if [[ $current_kind == stable ]]; then
        echo "skip beta: $version (we track stable releases now)"
        continue
      fi
      if [[ $(version_minor "$version") != $(version_minor "$current_version") ]]; then
        echo "skip beta: $version is not a beta of $(version_minor "$current_version")"
        continue
      fi
    fi
    if [[ "$key" > "$best_key" ]]; then
      best_key=$key
      target_version=$version
      target_commit=$commit
      if [[ $channel == beta ]]; then
        target_pin="beta-$(manifest_date "$tmp/$channel.toml")"
      else
        target_pin=${version%% *}
      fi
    fi
  done
fi

if [[ -z "$target_pin" ]]; then
  echo "nothing to do: no beta or stable build is newer than $current_version"
  output changed no
  exit 0
fi

echo "target: $target_pin = $target_version (rust-lang/rust@$target_commit)"

# A stable release must match its tag in rust-lang/rust.
if [[ $(version_kind "$target_version") == stable ]]; then
  tag=${target_version%% *}
  peeled=$(git ls-remote "$RUST_REPO" "refs/tags/$tag^{}" | cut -f1)
  if [[ -n "$peeled" && "$peeled" != "$target_commit" ]]; then
    die "tag $tag is $peeled, but the manifest says $target_commit"
  fi
fi

output target_pin "$target_pin"
output target_version "${target_version%% *}"
output base_pin "$current_pin"
output base_version "${current_version%% *}"
output base_commit "$current_commit"
output target_commit "$target_commit"

if [[ $dry_run == yes ]]; then
  echo "dry run: would update library/ from $current_pin to $target_pin"
  output changed no
  exit 0
fi

# --- Apply upstream's library/ change ------------------------------------------

git diff --quiet HEAD || die "working tree has uncommitted changes"

echo "fetching rust-lang/rust@$current_commit and @$target_commit"
git fetch --quiet --no-tags --depth=1 "$RUST_REPO" "$current_commit" "$target_commit"

# Print the tree of HEAD with library/ replaced by library/ of $1.
tree_with_library_of() { # commit
  local index="$tmp/index"
  rm -f "$index"
  GIT_INDEX_FILE=$index git read-tree HEAD
  GIT_INDEX_FILE=$index git rm -r -q --cached --ignore-unmatch library
  GIT_INDEX_FILE=$index git read-tree --prefix=library/ "$1:library"
  GIT_INDEX_FILE=$index git write-tree
}

tree_a=$(tree_with_library_of "$current_commit")
tree_b=$(tree_with_library_of "$target_commit")

subject="Update library/ to Rust ${target_version%% *}"
message="$subject

Upstream change: rust-lang/rust@$current_commit ($current_pin)
             to rust-lang/rust@$target_commit ($target_pin)"

conflicts=no
conflict_files=""
if [[ "$tree_a" == "$tree_b" ]]; then
  echo "library/ is unchanged between the two builds"
else
  commit_a=$(git commit-tree "$tree_a" -p HEAD -m "library/ at $current_pin")
  commit_b=$(git commit-tree "$tree_b" -p "$commit_a" -m "$message")
  if git cherry-pick --no-edit "$commit_b" > "$tmp/cherry-pick.log" 2>&1; then
    echo "applied upstream changes cleanly"
  elif [[ -n "$(git ls-files -u)" ]]; then
    conflicts=yes
    conflict_files=$(git ls-files -u | cut -f2 | sort -u)
    echo "conflicts in:"
    sed 's/^/  /' <<< "$conflict_files"
    git add -A -- library
    git -c core.editor=true cherry-pick --continue > /dev/null
  elif git diff --cached --quiet HEAD; then
    # The branch already has these upstream changes, so the cherry-pick is
    # empty. Skip it and still update the pin below.
    git cherry-pick --skip > /dev/null
    echo "library/ already has the upstream changes"
  else
    cat "$tmp/cherry-pick.log" >&2
    die "cherry-pick failed"
  fi
fi

# An earlier run may have committed conflict markers that nobody has resolved
# yet. Keep reporting those files until they are fixed.
leftover=$(git grep -l -E '^(<{7}|>{7}) ' HEAD -- library | sed 's/^HEAD://' || true)
if [[ -n "$leftover" ]]; then
  conflicts=yes
  echo "files with unresolved conflict markers:"
  sed 's/^/  /' <<< "$leftover"
  conflict_files=$(printf '%s\n%s\n' "$conflict_files" "$leftover" | sed '/^$/d' | sort -u)
fi

# --- Pin and VeriFast proofs ---------------------------------------------------

sed -i "s/^channel = \".*\"/channel = \"$target_pin\"/" rust-toolchain.toml
git commit --quiet -m "Pin the toolchain to $target_pin" rust-toolchain.toml

if [[ $skip_verifast == no && $conflicts == no ]]; then
  (cd verifast-proofs && ./patch-verifast-proofs.sh) || echo "warning: patch-verifast-proofs.sh failed"
  if ! git diff --quiet verifast-proofs; then
    git commit --quiet -m "Update VeriFast proofs" verifast-proofs
  fi
fi

output changed yes
output conflicts "$conflicts"

# --- PR body -------------------------------------------------------------------

if [[ -n "$pr_body" ]]; then
  {
    echo "Automated update of \`library/\` to Rust ${target_version%% *}."
    echo
    echo "| | Pin | Version | Upstream commit |"
    echo "|---|---|---|---|"
    echo "| From | \`$current_pin\` | ${current_version%% *} | rust-lang/rust@$current_commit |"
    echo "| To | \`$target_pin\` | ${target_version%% *} | rust-lang/rust@$target_commit |"
    echo
    echo "Upstream changes: https://github.com/rust-lang/rust/compare/$current_commit...$target_commit"
    echo
    if [[ $conflicts == yes ]]; then
      echo "> [!WARNING]"
      echo "> Applying the upstream changes produced conflicts. These files were committed"
      echo "> with conflict markers and need manual resolution:"
      echo ">"
      sed 's/^/> - `/; s/$/`/' <<< "$conflict_files"
    else
      echo "The upstream changes applied without conflicts."
    fi
    echo
    echo "This PR merges once every tool's CI job passes. A failing job shows which"
    echo "tool needs a newer version for this toolchain."
  } > "$pr_body"
fi
