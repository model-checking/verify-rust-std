#!/bin/bash
set -x -e

# `smallsort.rs-negative` derives all mutation targets dynamically from
# `../smallsort.rs/verified` and `../smallsort.rs/with-directives`, so no separate
# merge step is needed after updating `../smallsort.rs`.
true
