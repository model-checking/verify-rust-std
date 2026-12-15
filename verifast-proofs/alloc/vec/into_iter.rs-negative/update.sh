#!/usr/bin/env bash
set -euo pipefail

# The positive suite owns the snapshots.
bash -n "$(dirname -- "$0")/verify.sh"
