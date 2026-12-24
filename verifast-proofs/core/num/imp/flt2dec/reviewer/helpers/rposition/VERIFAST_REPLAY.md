# Optional fresh VeriFast replay

The small `verify.py` lane checks captured artifacts without depending on
VeriFast. This separate runner actually invokes the source-built verifier
against exact PR #850 proof/model bytes and three ghost/spec-only ablations.
It does not build the tools, execute target Rust, download anything, or rerun
the source comparator. The comparator result in the supplied baseline is
validated by the shared input checker.

Use the exact #850 checkout and the validated outputs of the bundle's
[primary source-built gate](../../replay/run_offline_primary.sh). Point
`--compiler` at that run's provisioned `selected_compiler` and `--gate`
at its completed `ch28-offline-gate`. Run as non-root inside a network
namespace with only loopback, for example on Ubuntu with `sudo` and
`unshare` available, from the reviewer bundle root:

```sh
sudo -n unshare --net runuser -u "$(id -un)" -- python3 -B \
  helpers/rposition/run_verifast_replay.py \
  --checkout /path/to/checkout --compiler /path/to/selected_compiler \
  --gate /path/to/ch28-offline-gate --out /path/to/new-rposition-output
```

The output directory must be new, outside the input and bundle directories,
with an existing parent. Python 3.11+ and GNU `timeout` are required for
this Linux replay. The checked compiler and runtime are supplied by the
primary gate; no Z3 Python bindings or Lean installation are needed for
this script. The default runs two cases concurrently; use `--jobs 1` for
lower memory or `--jobs 4` if resources permit.

The shared `replay/check_inputs.py` binds compiler files, runtime files,
source and profile, raw baseline proof/comparator logs, and baseline control
receipts before and after the replay. Each case uses a private runtime
copy and fresh temporary directories. The common flags are AArch64 GNU/Linux,
Rust 2024, release wrapping with overflow checks off, debug assertions off,
and `panic=unwind`.

| Case | Expected new verification result |
|---|---|
| Exact positive | Exit 0, 5,857 verified statements, release/unwind qualifier. |
| Remove iterator length observation | Exit 1 at the wrapper's index-bound postcondition, line 7012. |
| Remove normal index bound from `rposition` | Exit 1 at the wrapper's index-bound postcondition, line 7012. |
| Strengthen caller's assertion by one | Exit 1 at the caller's ghost assertion, line 7127. |

Expected failures must match the specific diagnostic and line, not merely
exit nonzero. The ablations match the pinned historical input hashes and
change no executable Rust. Raw logs remain in the supplied output
directory, not in this kit; `RPOSITION_RUNTIME_REPLAY.json` records safe
endpoint text, statuses, and hashes. The four results are local supplemental
checks, not a claim that the hosted #850 workflow ran these ablations or
that a bundled replay proves Rust provenance or verifier soundness.
