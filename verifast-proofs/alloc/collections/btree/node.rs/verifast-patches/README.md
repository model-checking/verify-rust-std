# B-tree VeriFast build

The build uses VeriFast `26.10` at
`f76012fb518703b1d98e243ac4f487f16877cfcb` and Rust
`nightly-2026-09-25`. The numbered patches apply in filename order.

| Patch | Interface |
| --- | --- |
| 0200 | External Rust specifications and MIR call translation |
| 0210 | Strict refinement of unwind and MIR Drop edges |
| 0215 | Preservation and verification of Rust overflow checks |
| 0216 | Refinement of raw pointer projections |
| 0220 | Checked local Drop contracts |
| 0230 | Closure contracts and cleanup ownership |
| 0234 | Phase 0 fixed-array MIR projections and constant indices |

Run `bash verify.sh --ci` from the proof directory to build from the pinned
revision and run both configurations. For an offline build, provide the
cached checkout and tools.

```bash
VERIFAST_OFFLINE=1 \
VERIFAST_SOURCE=/tmp/ch4-vf2610-dev/verifast \
VERIFAST_DEPS=/tmp/vfdeps-adf88dc \
VERIFAST_DECODER_BIN=/tmp/ch4-vf2610-dev/decoder/bin \
VERIFAST_CARGO_TARGET_DIR=/tmp/ch4-vf2610-dev/wave1c-cache/target \
bash verifast-patches/build.sh /tmp/ch4-phase0/tool
```

The Cargo dependency cache follows Cargo's normal configuration.
`VERIFAST_BUILD_JOBS` sets build parallelism. `VERIFAST_STOCK_RUST` selects
the stock release specification tree. The build copies stock `bin/` before
applying patches and checks a preexisting destination against the same
`bin/rust` tree. Verification overlays the external proof specifications
in its temporary directory.
