#!/usr/bin/env bash
set -euo pipefail

# The fixtures derive their inputs from the positive proof on every run.
# Keep failure diagnostics and anchors explicit when reviewing source updates.
source "$(dirname "$0")/../mod.rs/suite.sh"
check_snapshots
