#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
cp ../../../../library/core/src/slice/iter.rs original/slice/iter.rs
cp ../../../../library/core/src/slice/iter/macros.rs original/slice/iter/macros.rs
