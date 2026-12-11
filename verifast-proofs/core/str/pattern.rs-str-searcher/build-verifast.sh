#!/bin/bash
set -euo pipefail
exec bash "$(dirname "$0")/tooling/build-verifast.sh" "$@"
