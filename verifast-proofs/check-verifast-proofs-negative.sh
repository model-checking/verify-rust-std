#!/bin/bash

set -e -x

cd "$(dirname "$0")"
export PATH=`pwd`:$PATH

cd alloc
  cd collections
    cd linked_list.rs-negative
      bash verify.sh
    cd ..
  cd ..
  cd vec
    cd extract_if.rs-negative
      bash verify.sh
    cd ..
    cd into_iter.rs-negative
      bash verify.sh
    cd ..
    cd spec_iter.rs-negative
      bash verify.sh
    cd ..
  cd ..
cd ..
