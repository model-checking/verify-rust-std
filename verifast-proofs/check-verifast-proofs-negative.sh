#!/bin/bash

set -e -x

cd "$(dirname "$0")"
export PATH=`pwd`:$PATH

# The B-tree negative suite uses the Linux x86_64 VeriFast dependency archive.
if [[ $(uname -sm) == 'Linux x86_64' ]]; then
  if [[ -n "${VERIFAST_HOME:-}" ]]; then
    bash alloc/collections/btree/node.rs-negative/verify.sh
  else
    bash alloc/collections/btree/node.rs-negative/verify.sh --ci
  fi
fi

cd alloc
  cd collections
    cd linked_list.rs-negative
      bash verify.sh
    cd ..
  cd ..
cd ..
