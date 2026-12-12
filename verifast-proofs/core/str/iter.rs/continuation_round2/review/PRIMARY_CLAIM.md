# Challenge 22 primary submission claim

## What this patch claims

- The repository R1 and R2 pipelines bind their proof copies to the pinned native `str::iter` and `str::pattern` sources.
- The main generic proof checks all 16 challenge target slots for arbitrary string lengths.
- The main profile checks 2,404 verifier statements in each debug-assertion mode.
- The composed-client profile checks 2,511 verifier statements in each mode.
- Four semantic negative controls reject the intended invalid variants.
- Both normalized source-refinement checks pass in the recorded local replay.

## What is deliberately outside this claim

- The callback field-variance experimental verifier extension is not a prerequisite, is not executed by the primary workflow, and is not needed for the 2,404/2,511 results.
- The optional concrete Char and callback profiles are supporting evidence, not replacements for the generic Pattern-module assumptions.
- No remote workflow run, maintainer approval, merge, or award is claimed.

## Review decision that remains

The central semantic review question is whether the external Pattern specification faithfully instantiates Challenge 22's permission to assume the safety and functional correctness of `pattern.rs`. The exact interface is enumerated in `ASSUMPTION_LEDGER.json`; it is not hidden behind the shorthand “seven assumptions.”
