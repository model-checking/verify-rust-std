set -x -e

# Negative proof delegates source tracking to ../mod.rs and injects its UB
# mutation dynamically in verify.sh, so updating ../mod.rs keeps it in sync.
true
