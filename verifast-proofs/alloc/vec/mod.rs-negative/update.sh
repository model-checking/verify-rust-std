#!/usr/bin/env bash
set -euo pipefail
# Negative suite shares the positive suite's original/ snapshots via ../mod.rs/suite.sh.
exec bash "$(dirname "$0")/../mod.rs/update.sh"
