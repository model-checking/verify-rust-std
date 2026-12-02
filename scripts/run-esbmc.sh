#!/bin/bash

set -e

##############
# PARAMETERS #
##############
target=$1/kani_verify_std/target/x86_64-unknown-linux-gnu/debug
supported_regex=$2
unsupported_regex=neg

# ESBMC reads CBMC goto binaries directly since v8.4, so Kani's output needs no conversion.
esbmc_url=https://github.com/esbmc/esbmc/releases/download/v8.7/esbmc-linux.zip
esbmc=esbmc/release/bin/esbmc

if [ ! -d "$target" ]; then
    echo "Kani build directory not found: $target" >&2
    exit 1
fi

##########
# SCRIPT #
##########

echo "Checking contracts with ESBMC"

if [ ! -x "$esbmc" ]; then
    echo "ESBMC not found. Downloading..."
    mkdir -p esbmc
    wget -q -O esbmc/esbmc-linux.zip $esbmc_url
    unzip -q -o esbmc/esbmc-linux.zip -d esbmc
    chmod +x $esbmc
fi

checked=0
shopt -s nullglob
# Cargo may place contracts in debug/deps or per-package debug/build/PKG/HASH/out directories.
for binary in "$target"/deps/*.out "$target"/build/*/*/out/*.out; do
    name=${binary##*/}
    [[ $name != *.symtab.out ]] || continue
    grep -q -- "$supported_regex" <<< "$name" || continue
    # A file name looks like 'core-58cefd8dce4133f9__RNvNtNtCs9uKEoH8KKW4_4core3num6verify24checked_unchecked_add_i8.out'.
    # The entrypoint of the contract would be _RNvNtNtCs9uKEoH8KKW4_4core3num6verify24checked_unchecked_add_i8
    [[ $name =~ (_RNv.*)\.out$ ]] || continue
    contract=${BASH_REMATCH[1]}
    if [[ $contract =~ $unsupported_regex ]]; then
        continue
    fi
    echo "Processing: $contract"
    # A failed reachability_check or cover means "reachable" or "satisfiable", not a bug.
    "$esbmc" --binary "$binary" --function "$contract" \
        --ignore-property-class reachability_check --ignore-property-class cover < /dev/null
    checked=$((checked + 1))
done

if [ "$checked" -eq 0 ]; then
    echo "No contract matching '$supported_regex' was checked"
    exit 1
fi
