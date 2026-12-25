#!/usr/bin/env python3
"""Verify audited structural pins for Challenge 8 (smallsort.rs).

Checks:
1. Exact SHA-256 pin of `unsafe fn insert_tail` in `original/slice/sort/shared/smallsort.rs`
   (which `verify.sh` diffs byte-for-byte against `library/core/src/slice/sort/shared/smallsort.rs`
   and refinement-checks against `with-directives/`, `verified/`, and `verified_default/`).
   This guarantees `gap_guard` is never forgotten, moved, or wrapped in `ManuallyDrop`, so
   normal scope exit unconditionally runs our zero-assume verified `CopyOnDrop::drop`.
2. In both `verified/` and `verified_default/`:
   - `extend_both_halves_steps__VeriFast_wrapper` contains zero `assume_correct` and zero
     `assume(` statements.
   - `extend_both_halves_steps__VeriFast_wrapper` and `extend_both_halves__VeriFast_wrapper`
     have byte-identical parameter lists and `req`/`ens` specifications.
   - `extend_both_halves__VeriFast_wrapper` has the exact pinned 1-line `for offset in [offset0, offset1]`
     body calling `extend_presorted_half__VeriFast_wrapper`.
"""

import hashlib
import pathlib
import sys

EXPECTED_INSERT_TAIL_SHA256 = (
    "6eee51dd481c46258e73f0659e3c831ddaffbd574a4369f5fcbe49e541371602"
)
EXPECTED_EXTEND_BOTH_HALVES_BODY_SHA256 = (
    "476394c2d7c9ace54d01d067a15172b37b45087c1853af3912fc4b01b273f162"
)


def extract_rust_fn_with_spec(text: str, marker: str) -> tuple[str, str]:
    """Return (header_and_spec_before_body, rust_body) for a top-level fn starting at marker."""
    idx = text.find("\n" + marker)
    if idx != -1:
        start = idx + 1
    elif text.startswith(marker):
        start = 0
    else:
        raise ValueError(f"function marker not found: {marker!r}")

    i = start
    n = len(text)
    depth = 0
    body_start = None
    in_line_comment = False
    block_comment_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
            i += 1
            continue
        if block_comment_depth > 0:
            if ch == "/" and nxt == "*":
                block_comment_depth += 1
                i += 2
            elif ch == "*" and nxt == "/":
                block_comment_depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            if ch == "\\":
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == "/" and nxt == "/":
            in_line_comment = True
            i += 2
            continue
        if ch == "/" and nxt == "*":
            block_comment_depth = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "{":
            if depth == 0:
                body_start = i
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0 and body_start is not None:
                return text[start:body_start], text[body_start : i + 1]
        i += 1
    raise ValueError(f"unterminated function body for marker: {marker!r}")


def check_proof_dir(proof_dir: pathlib.Path) -> int:
    orig_ss = proof_dir / "original/slice/sort/shared/smallsort.rs"
    orig_text = orig_ss.read_text()

    # 1. Pin `insert_tail` verbatim so `gap_guard` drop cannot be skipped (e.g. via `mem::forget`).
    ins_hdr, ins_body = extract_rust_fn_with_spec(orig_text, "unsafe fn insert_tail<")
    ins_full = ins_hdr + ins_body
    ins_sha = hashlib.sha256(ins_full.encode("utf-8")).hexdigest()
    if ins_sha != EXPECTED_INSERT_TAIL_SHA256:
        print(
            f"ERROR: insert_tail SHA-256 pin mismatch in {orig_ss}:\n"
            f"  got:      {ins_sha}\n"
            f"  expected: {EXPECTED_INSERT_TAIL_SHA256}\n"
            "  (insert_tail is pinned to guarantee gap_guard executes CopyOnDrop::drop on scope exit)",
            file=sys.stderr,
        )
        return 1
    if "forget" in ins_body:
        print(
            f"ERROR: unexpected 'forget' inside insert_tail in {orig_ss}",
            file=sys.stderr,
        )
        return 1

    # 2. Check both Pass 1 (`verified`) and Pass 2 (`verified_default`) two-step proof and bridge pin.
    for tree in ("verified", "verified_default"):
        ver_ss = proof_dir / tree / "slice/sort/shared/smallsort.rs"
        ver_text = ver_ss.read_text()

        # Defense-in-depth: also reject any `forget` inside `insert_tail` in verified trees.
        _, ver_ins_body = extract_rust_fn_with_spec(ver_text, "unsafe fn insert_tail<")
        if "forget" in ver_ins_body:
            print(
                f"ERROR: unexpected 'forget' inside insert_tail in {ver_ss}",
                file=sys.stderr,
            )
            return 1

        steps_hdr, steps_body = extract_rust_fn_with_spec(
            ver_text, "unsafe fn extend_both_halves_steps__VeriFast_wrapper<"
        )
        if "assume_correct" in steps_hdr or "assume_correct" in steps_body:
            print(
                f"ERROR: extend_both_halves_steps__VeriFast_wrapper must not use assume_correct in {ver_ss}",
                file=sys.stderr,
            )
            return 1
        if "assume(" in steps_hdr or "assume(" in steps_body:
            print(
                f"ERROR: extend_both_halves_steps__VeriFast_wrapper must not use assume(...) in {ver_ss}",
                file=sys.stderr,
            )
            return 1

        bridge_hdr, bridge_body = extract_rust_fn_with_spec(
            ver_text, "unsafe fn extend_both_halves__VeriFast_wrapper<"
        )
        steps_norm = steps_hdr.replace(
            "extend_both_halves_steps__VeriFast_wrapper", "FN", 1
        ).strip()
        bridge_norm = (
            bridge_hdr.replace("extend_both_halves__VeriFast_wrapper", "FN", 1)
            .replace("//@ assume_correct", "")
            .strip()
        )
        if steps_norm != bridge_norm:
            print(
                f"ERROR: contract mismatch between extend_both_halves_steps__VeriFast_wrapper "
                f"and extend_both_halves__VeriFast_wrapper in {ver_ss}",
                file=sys.stderr,
            )
            return 1

        bridge_sha = hashlib.sha256(bridge_body.encode("utf-8")).hexdigest()
        if bridge_sha != EXPECTED_EXTEND_BOTH_HALVES_BODY_SHA256:
            print(
                f"ERROR: extend_both_halves__VeriFast_wrapper body SHA-256 pin mismatch in {ver_ss}:\n"
                f"  got:      {bridge_sha}\n"
                f"  expected: {EXPECTED_EXTEND_BOTH_HALVES_BODY_SHA256}",
                file=sys.stderr,
            )
            return 1

    print(
        "OK: insert_tail drop-guard SHA-256 pin and extend_both_halves contract/body pins verified."
    )
    return 0


def main() -> int:
    proof_dir = (
        pathlib.Path(sys.argv[1]).resolve()
        if len(sys.argv) > 1
        else pathlib.Path(__file__).resolve().parent
    )
    return check_proof_dir(proof_dir)


if __name__ == "__main__":
    sys.exit(main())
