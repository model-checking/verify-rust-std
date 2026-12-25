#!/bin/bash

set -e -x

export VFVERSION=26.10

python3 run_mutants.py
