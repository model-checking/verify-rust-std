# Toolchain Updates

`library/` in this repository tracks the latest Rust stable release
([#790](https://github.com/model-checking/verify-rust-std/issues/790)).
Verification tools therefore need to support one new Rust release every six weeks, not a new nightly every day.

## The rule

- `library/` matches `library/` at the [rust-lang/rust](https://github.com/rust-lang/rust) tag of the latest stable release, first `1.N.0` and then any patch release `1.N.P`, plus the contracts and harnesses in this repository.
- `rust-toolchain.toml` pins that release exactly, for example `channel = "1.102.0"`.
- An update merges only when every participating tool passes on the update PR. The target is 7 days after the release.

<!-- Remove this paragraph once the transition ends (#790). -->
Until Rust 1.102.0 ships on 2027-02-04, `library/` moves from a 1.102 nightly to the 1.102 beta, pinned as a dated beta (`beta-YYYY-MM-DD`).

## Calendar

Rust ships a stable release every six weeks, on a Thursday. Each release is in beta for about six weeks first.

| Release | Beta from | Stable | Tools ready by |
|---|---|---|---|
| 1.102.0 | 2026-12-22 | 2027-02-04 | 2027-02-11 |
| 1.103.0 | 2027-02-02 | 2027-03-18 | 2027-03-25 |
| 1.104.0 | 2027-03-16 | 2027-04-29 | 2027-05-06 |
| 1.105.0 | 2027-04-27 | 2027-06-10 | 2027-06-17 |

Patch releases have the same deadline, counted from the day the patch release ships.

## Requirements for tools

A participating tool is any tool whose CI job in this repository analyzes `library/`. Each participating tool must:

1. **Support each new release within 7 days.** The deadline is the same for every tool.
2. **Use a toolchain that can analyze that release's library.** Any toolchain is fine: the exact stable release, a dated beta, or a nightly. Tools built on rustc internals should use the exact stable release (`1.N.P`) with the `rustc-dev` component and `RUSTC_BOOTSTRAP=1`, because that compiler is the only one guaranteed to match the library.
3. **Keep its CI job reliable.** The job runs on `pull_request` and `merge_group`, fails when the tool doesn't actually run, and is a required check.
4. **Keep its pin up to date.** Bump the tool's version in this repository, in the update PR or in a follow-up PR.

Use the beta period to prepare: the beta of the next release is available about six weeks before it ships.

## How updates happen

![How the Update library workflow works](toolchain-updates.svg)

The [Update library](https://github.com/model-checking/verify-rust-std/actions/workflows/update-library.yml) workflow (`.github/workflows/update-library.yml`) runs every 4 hours:

1. It reads the current pin from `rust-toolchain.toml` and checks the beta and stable channels on `static.rust-lang.org` for a newer build. While the pin is a 1.N nightly or beta, it accepts newer 1.N betas and any newer stable release. Once the pin is a stable release, it accepts only newer stable releases. It never goes backwards.
2. It applies the upstream change to `library/`, from the current pin to the new build, on top of `main` as a three-way merge. Our contracts and harnesses are kept.
3. It updates `rust-toolchain.toml` and the [VeriFast proof copies](tools/verifast.md).
4. It opens a PR titled "Update library/ to Rust 1.N.P" from the branch `update-library/next`. If that PR is still open when a newer build comes out, the workflow adds the newer update on top of the branch. It never force-pushes a branch that has an open PR.

## Landing an update PR

<!-- Update the "Starting CI" bullet once #863 is fixed. -->
- **Starting CI.** Unless the repository has a GitHub App configured for the workflow (secrets `UPDATE_APP_ID` and `UPDATE_APP_PRIVATE_KEY`), CI doesn't start on its own when the workflow opens or updates the PR. Close and reopen the PR to run CI. This is tracked in [#863](https://github.com/model-checking/verify-rust-std/issues/863).
- **Conflicts.** If the upstream change conflicts with our changes, the workflow commits the files with conflict markers and the PR title ends with "(conflicts)". Resolve them in new commits on the branch. Until they are resolved, later runs keep listing those files.
- **Broken proofs.** Fix them in new commits on the branch.
- **Tool pins.** Bump any tool that needs a newer version for the new toolchain.
- **Merging.** Once every participating tool passes and the PR is approved, merge it like any other PR.

## Running the workflow by hand

- **From GitHub:** go to Actions → Update library → Run workflow.
  - `dry_run` only prints what the workflow would do.
  - `target` picks a specific toolchain instead of the newest allowed build, for example `beta-2026-12-22`, `1.102.0` or `nightly-2026-12-18`.
- **Locally:** run `scripts/update-library.sh --dry-run` to see the decision, or `scripts/update-library.sh --target <pin> --skip-verifast` to apply an update on your current branch.
