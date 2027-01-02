#!/usr/bin/env python3
"""Verify audited structural pins and exact trust-boundary allowlists for Challenge 8 (smallsort.rs).

Uses a comment- and string-aware Rust/VeriFast scanner so commented-out decoys,
`#[cfg(...)]` dead code, duplicate definitions, whitespace variations (`assume (x)`),
and same-line comment tricks (`assume(x); // intrinsics::assume`) are all rejected.

Checks:
1. Zero `#[cfg(...)]` attributes across all proof Rust files.
2. Exact SHA-256 pin of `unsafe fn insert_tail` (appearing exactly once) in
   `original/slice/sort/shared/smallsort.rs`, plus optional byte-identity check
   against `library/core/src/slice/sort/shared/smallsort.rs` (`--library`), and
   no `forget` identifier inside `insert_tail` in `original/`, `verified/`, or
   `verified_default/`.
3. Exact SHA-256 pins of ALL 24 `assume_correct` items (4 `lib.rs` shims +
   20 `*__VeriFast_wrapper` helpers) across both `verified/` and `verified_default/`,
   each appearing exactly once, with zero stray `assume_correct` tokens elsewhere.
4. Exact SHA-256 pin of `extend_both_halves_steps__VeriFast_wrapper` (appearing
   exactly once in `verified/` and `verified_default/`, containing zero
   `assume_correct` and zero `assume(` tokens), byte-identical `req`/`ens` contract
   parity with `extend_both_halves__VeriFast_wrapper`, and exact SHA-256 pin of
   `extend_both_halves__VeriFast_wrapper`'s 1-line `for offset in [offset0, offset1]` body.
5. Exact per-match multiset allowlist for EVERY `\\bassume\\s*\\(` occurrence across
   `verified/`, `verified_default/`, and `non_vacuity_client.rs` (zero `assume(false)`).
"""

import argparse
from collections import Counter
import hashlib
import pathlib
import re
import sys

EXPECTED_INSERT_TAIL_SHA256 = (
    "6eee51dd481c46258e73f0659e3c831ddaffbd574a4369f5fcbe49e541371602"
)
EXPECTED_EXTEND_BOTH_HALVES_STEPS_SHA256 = (
    "4a1a6175030c097c1ca25000fa00acfd0dd3f76a5260216720859c3b61ac505b"
)
EXPECTED_EXTEND_BOTH_HALVES_BODY_SHA256 = (
    "476394c2d7c9ace54d01d067a15172b37b45087c1853af3912fc4b01b273f162"
)

EXPECTED_LIB_ASSUME_CORRECT_SHAS = {
    "abort_immediate": "bae3be146e24426cd2351963e3a9d2665d981e72646a1def6ec32e49afe7eb81",
    "assume": "2cd147d78eb493393666c9fb8e261f039c7c0b46fd3364962af9f43b40f68de7",
    "from_raw_parts_mut": "85398a8dabb7ec87a6e5cef4410fc3aa35554f6e4aef44bb7e239d8ce01cae16",
    "from_raw_parts": "48e8d4ded45a93c37af35457cfcbb87f06466156dad606b02f5aa6e58bfe68c9",
}

EXPECTED_SMALLSORT_ASSUME_CORRECT_SHAS = {
    "slice_as_mut_ptr__VeriFast_wrapper": "26726550076b04d7b8711c607b5be0e791d9d21aaa6c7050b7d344086fbab112",
    "slice_as_mut_ptr_mu__VeriFast_wrapper": "a516e7b54d10e6b1d1d0d4ec03f725c9afe8600cb97daa9d7f7108c924471f0f",
    "slice_as_ptr__VeriFast_wrapper": "f2fd1ccb2c9de7c34bd8a2e22f752eb1154d5c751bbb26193c90c9e492029e05",
    "slice_as_ptr_freeze__VeriFast_wrapper": "25c0a89cd5edc4575d4750420322ae9d48157442f33c93aa619b4a337add759f",
    "mut_ptr_read__VeriFast_wrapper": "85b9481a1650df55ad61088aa648ed9dfd65639622b7550aae09ff104ce6f047",
    "select_unpredictable__VeriFast_wrapper": "50695ae48e4d31c2a790d6d1b78590a3abc5cd82516089fe079057eb96ede0c5",
    "usize_is_multiple_of_2__VeriFast_wrapper": "71ad154e4b9455ad995f8f391d927901b298b85cf45082e4b943b3f78dae85af",
    "const_ptr_wrapping_add_1__VeriFast_wrapper": "d59eb9def47bbd8780b936b3c3a002bb886d71135ac80a114543f9c7797367e5",
    "const_ptr_wrapping_sub__VeriFast_wrapper": "b29f06ebae946633f529f124d74f89ae255d4e6fcfc0c88ee55560d2df0b6f78",
    "maybe_uninit_uninit_48__VeriFast_wrapper": "99e6dc61e9c2c5f163d4759fdc57b3d84ef795cc0e8876b1f459b41b5c328c1e",
    "maybe_uninit_as_mut_ptr_48__VeriFast_wrapper": "ee3a09343b5406b51b51a5b3677d592c6b0e04603e54a635a51b2e41109d0f70",
    "maybe_uninit_uninit_32__VeriFast_wrapper": "e003d1b11bbef5534d1b15e06b194ad26005f67cfe00435ea33d8bd5232e6301",
    "maybe_uninit_as_mut_ptr_32__VeriFast_wrapper": "94154196588619c084b82f9e5af2bbefa5731a3bc9a314d1a8ada48315fa8d4f",
    "mem_forget_CopyOnDrop__VeriFast_wrapper": "f203989cbc70ac7ac1a07e58ea785df6f9127d7549e5af024931fca414644f69",
    "unstable_freeze_small_sort_threshold__VeriFast_wrapper": "6d1824ad02806c5198a7f02c865014187f90e1ffe26e9eee10b97133c960f195",
    "unstable_freeze_small_sort__VeriFast_wrapper": "6b4da0d23c8d96c6ebd6dfa8b2c9485fa25a9fd62f95d4ff77861d5a52b6a2c4",
    "extend_both_halves__VeriFast_wrapper": "d10a948d478db5c5fb370f65299c0cf5a198d822975a7cf3d90b09739f624b92",
    "call_is_less__VeriFast_wrapper": "0bdff9280f108b974050d703adf397b179cdf36e4f0c0dfcb40be60681a113c8",
    "call_is_less_freeze__VeriFast_wrapper": "25dd2d0b2a0f67b8f28fd6ae6a6853003a3995360ff5a60aaad4e914c78c6600",
    "call_is_less_with_guard__VeriFast_wrapper": "11b5756d5ee12e22e2512fcdbd16d8a4d1683b06c373137abdc705d286ff293f",
}

EXPECTED_ASSUME_CALLS = {
    "verified": {
        "lib.rs": Counter({"fn assume(b: bool)": 1}),
        "slice/sort/shared/smallsort.rs": Counter(
            {
                "intrinsics::assume(len_div_2 != 0)": 1,
                "assume(st == 1)": 1,
                "assume(std::mem::size_of::<T>() <= usize::MAX / 48)": 6,
                "assume(v.len() <= usize::MAX - 16)": 6,
            }
        ),
    },
    "verified_default": {
        "lib.rs": Counter({"fn assume(b: bool)": 1}),
        "slice/sort/shared/smallsort.rs": Counter(
            {
                "intrinsics::assume(len_div_2 != 0)": 1,
                "assume(st == 1)": 1,
                "assume(std::mem::size_of::<T>() <= usize::MAX / 48)": 4,
                "assume(v.len() <= usize::MAX - 16)": 4,
            }
        ),
    },
}

FN_DEF_RE = re.compile(
    r"(?:^|\n)([ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:default\s+)?(?:const\s+)?(?:unsafe\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\b)"
)
ASSUME_CALL_RE = re.compile(r"\bassume\s*\(")
ASSUME_CORRECT_RE = re.compile(r"\bassume_correct\b")
CFG_ATTR_RE = re.compile(r"#\s*\[\s*cfg\s*\(")


def _blank_preserve_newlines(seg: str) -> str:
    return "".join("\n" if c == "\n" else " " for c in seg)


def _strip_inner_line_comments_in_vf_block(seg: str) -> str:
    """Inside a `/*@ ... @*/` annotation block, blank out `//` comments up to newline or `@*/`."""
    out = []
    i = 0
    n = len(seg)
    while i < n:
        if seg[i] == "/" and i + 1 < n and seg[i + 1] == "/":
            j = i + 2
            while j < n and seg[j] != "\n":
                if seg[j : j + 3] == "@*/":
                    break
                j += 1
            out.append(" " * (j - i))
            i = j
        else:
            out.append(seg[i])
            i += 1
    return "".join(out)


def strip_comments_and_strings(text: str, keep_vf: bool) -> str:
    """Blank out Rust comments and string literals while preserving exact byte offsets and newlines.

    When `keep_vf` is True, VeriFast `//@` line annotations and `/*@ ... @*/` block annotations
    are retained (with ordinary `//` comments inside `/*@ ... @*/` blanked out).
    """
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        nxt2 = text[i + 2] if i + 2 < n else ""

        # Line comment: `//` (keep if `//@` and `keep_vf`)
        if ch == "/" and nxt == "/":
            j = text.find("\n", i)
            if j == -1:
                j = n
            if keep_vf and nxt2 == "@":
                out.append(text[i:j])
            else:
                out.append(" " * (j - i))
            i = j
            continue

        # Nested block comment: `/* ... */` (keep if `/*@ ... @*/` and `keep_vf`)
        if ch == "/" and nxt == "*":
            is_vf = keep_vf and (nxt2 == "@")
            start = i
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            seg = text[start:i]
            if is_vf:
                out.append(_strip_inner_line_comments_in_vf_block(seg))
            else:
                out.append(_blank_preserve_newlines(seg))
            continue

        # Raw string literal: r"..." or r#"..."# (not preceded by identifier char)
        if ch == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            j = i + 1
            hashes = 0
            while j < n and text[j] == "#":
                hashes += 1
                j += 1
            if j < n and text[j] == '"':
                start = i
                i = j + 1
                end_delim = '"' + ("#" * hashes)
                end_pos = text.find(end_delim, i)
                if end_pos == -1:
                    i = n
                else:
                    i = end_pos + len(end_delim)
                out.append(_blank_preserve_newlines(text[start:i]))
                continue

        # Standard string literal: "..."
        if ch == '"':
            start = i
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(_blank_preserve_newlines(text[start:i]))
            continue

        out.append(ch)
        i += 1
    return "".join(out)


def extract_all_fn_defs(raw: str) -> list[tuple[str, int, int, str, str]]:
    """Extract every Rust fn definition with a body outside comments/strings.

    Returns list of (name, start_offset, end_offset, header_and_spec, body).
    """
    code = strip_comments_and_strings(raw, keep_vf=False)
    fns = []
    n = len(code)
    for m in FN_DEF_RE.finditer(code):
        start = m.start(1)
        name = m.group(2)
        i = m.end(1)
        paren = 0
        bracket = 0
        body_start = None
        while i < n:
            c = code[i]
            if c == "(":
                paren += 1
            elif c == ")":
                paren -= 1
            elif c == "[":
                bracket += 1
            elif c == "]":
                bracket -= 1
            elif c == ";" and paren == 0 and bracket == 0:
                body_start = None
                break
            elif c == "{" and paren == 0 and bracket == 0:
                body_start = i
                break
            i += 1
        if body_start is None:
            continue
        depth = 0
        j = body_start
        while j < n:
            if code[j] == "{":
                depth += 1
            elif code[j] == "}":
                depth -= 1
                if depth == 0:
                    fns.append((name, start, j + 1, raw[start:body_start], raw[body_start : j + 1]))
                    break
            j += 1
    return fns


def require_unique_fn(
    fns: list[tuple[str, int, int, str, str]], name: str, path: pathlib.Path
) -> tuple[str, int, int, str, str]:
    matches = [f for f in fns if f[0] == name]
    if len(matches) != 1:
        raise ValueError(
            f"expected exactly 1 definition of fn {name!r} in {path}, found {len(matches)}"
        )
    return matches[0]


def extract_assume_calls(raw: str) -> list[tuple[int, str]]:
    """Return every `\\bassume\\s*\\(` match in Rust code or VeriFast annotations as (line_no, normalized_call)."""
    cleaned = strip_comments_and_strings(raw, keep_vf=True)
    results = []
    n = len(cleaned)
    for m in ASSUME_CALL_RE.finditer(cleaned):
        start = m.start()
        line_no = cleaned.count("\n", 0, start) + 1
        open_paren = m.end() - 1
        depth = 0
        j = open_paren
        while j < n:
            if cleaned[j] == "(":
                depth += 1
            elif cleaned[j] == ")":
                depth -= 1
                if depth == 0:
                    j += 1
                    break
            j += 1
        arg_expr = cleaned[start:j]
        prefix = cleaned[max(0, start - 20) : start]
        if re.search(r"intrinsics\s*::\s*$", prefix):
            full = "intrinsics::" + arg_expr
        elif re.search(r"\bfn\s+$", prefix):
            full = "fn " + arg_expr
        else:
            full = arg_expr
        # Normalize internal whitespace runs (keep single spaces) while rejecting `assume (`
        norm = re.sub(r"\s+", " ", full.strip())
        results.append((line_no, norm))
    return results


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def check_no_cfg(path: pathlib.Path, raw: str) -> None:
    code = strip_comments_and_strings(raw, keep_vf=False)
    m = CFG_ATTR_RE.search(code)
    if m:
        line_no = code.count("\n", 0, m.start()) + 1
        raise ValueError(f"disallowed #[cfg(...)] attribute at {path}:{line_no}")


def check_proof_dir(proof_dir: pathlib.Path, library_path: pathlib.Path | None = None) -> int:
    try:
        # 0. Reject #[cfg(...)] across all proof source files.
        checked_paths = [
            proof_dir / "original/lib.rs",
            proof_dir / "original/slice/sort/shared/smallsort.rs",
            proof_dir / "with-directives/lib.rs",
            proof_dir / "with-directives/slice/sort/shared/smallsort.rs",
            proof_dir / "verified/lib.rs",
            proof_dir / "verified/slice/sort/shared/smallsort.rs",
            proof_dir / "verified_default/lib.rs",
            proof_dir / "verified_default/slice/sort/shared/smallsort.rs",
        ]
        client_path = proof_dir / "non_vacuity_client.rs"
        if client_path.exists():
            checked_paths.append(client_path)
        for p in checked_paths:
            if p.exists():
                check_no_cfg(p, p.read_text())

        # 1. Pin `insert_tail` in `original/` (+ verify byte-identity with `library/` when supplied).
        orig_ss = proof_dir / "original/slice/sort/shared/smallsort.rs"
        orig_text = orig_ss.read_text()
        if library_path is not None:
            lib_text = library_path.read_text()
            if orig_text != lib_text:
                raise ValueError(
                    f"{orig_ss} differs from upstream {library_path}"
                )

        orig_fns = extract_all_fn_defs(orig_text)
        _, _, _, ins_hdr, ins_body = require_unique_fn(orig_fns, "insert_tail", orig_ss)
        ins_sha = sha256_str(ins_hdr + ins_body)
        if ins_sha != EXPECTED_INSERT_TAIL_SHA256:
            raise ValueError(
                f"insert_tail SHA-256 pin mismatch in {orig_ss}:\n"
                f"  got:      {ins_sha}\n"
                f"  expected: {EXPECTED_INSERT_TAIL_SHA256}\n"
                "  (insert_tail is pinned to guarantee gap_guard executes CopyOnDrop::drop on scope exit)"
            )
        if re.search(r"\bforget\b", strip_comments_and_strings(ins_body, keep_vf=False)):
            raise ValueError(f"unexpected 'forget' inside insert_tail in {orig_ss}")

        # 2. Check `non_vacuity_client.rs` has zero `assume_correct` and zero `assume(`.
        if client_path.exists():
            client_raw = client_path.read_text()
            client_vf = strip_comments_and_strings(client_raw, keep_vf=True)
            if ASSUME_CORRECT_RE.search(client_vf):
                raise ValueError(f"disallowed assume_correct in {client_path}")
            client_assumes = extract_assume_calls(client_raw)
            if client_assumes:
                raise ValueError(f"disallowed assume(...) in {client_path}: {client_assumes}")

        # 3. Check both Pass 1 (`verified`) and Pass 2 (`verified_default`) completely.
        for tree in ("verified", "verified_default"):
            # 3a. `lib.rs`: pin all 4 `assume_correct` shims + exact `assume(` allowlist.
            lib_rs = proof_dir / tree / "lib.rs"
            lib_raw = lib_rs.read_text()
            lib_vf = strip_comments_and_strings(lib_raw, keep_vf=True)
            lib_fns = extract_all_fn_defs(lib_raw)

            lib_ac_tokens = ASSUME_CORRECT_RE.findall(lib_vf)
            if len(lib_ac_tokens) != len(EXPECTED_LIB_ASSUME_CORRECT_SHAS):
                raise ValueError(
                    f"{lib_rs} has {len(lib_ac_tokens)} assume_correct tokens "
                    f"(expected exactly {len(EXPECTED_LIB_ASSUME_CORRECT_SHAS)})"
                )
            for fn_name, expected_sha in EXPECTED_LIB_ASSUME_CORRECT_SHAS.items():
                _, _, _, hdr, body = require_unique_fn(lib_fns, fn_name, lib_rs)
                if not ASSUME_CORRECT_RE.search(strip_comments_and_strings(hdr + body, keep_vf=True)):
                    raise ValueError(f"expected assume_correct on {fn_name} in {lib_rs}")
                got_sha = sha256_str(hdr + body)
                if got_sha != expected_sha:
                    raise ValueError(
                        f"lib.rs shim {fn_name} SHA-256 pin mismatch in {lib_rs}:\n"
                        f"  got:      {got_sha}\n"
                        f"  expected: {expected_sha}"
                    )

            lib_assume_calls = extract_assume_calls(lib_raw)
            lib_counter = Counter(call for _, call in lib_assume_calls)
            if lib_counter != EXPECTED_ASSUME_CALLS[tree]["lib.rs"]:
                raise ValueError(
                    f"unexpected assume(...) set in {lib_rs}:\n"
                    f"  got:      {dict(lib_counter)}\n"
                    f"  expected: {dict(EXPECTED_ASSUME_CALLS[tree]['lib.rs'])}\n"
                    f"  matches:  {lib_assume_calls}"
                )

            # 3b. `slice/sort/shared/smallsort.rs`: pin `insert_tail` safety, all 20
            # `assume_correct` wrappers, `extend_both_halves_steps__VeriFast_wrapper`,
            # contract parity, bridge body pin, and exact `assume(` allowlist.
            ver_ss = proof_dir / tree / "slice/sort/shared/smallsort.rs"
            ver_raw = ver_ss.read_text()
            ver_vf = strip_comments_and_strings(ver_raw, keep_vf=True)
            ver_fns = extract_all_fn_defs(ver_raw)

            # Defense-in-depth on `insert_tail` in verified trees.
            _, _, _, _, ver_ins_body = require_unique_fn(ver_fns, "insert_tail", ver_ss)
            if re.search(r"\bforget\b", strip_comments_and_strings(ver_ins_body, keep_vf=False)):
                raise ValueError(f"unexpected 'forget' inside insert_tail in {ver_ss}")

            # Verify exact count & SHA-256 of every `assume_correct` wrapper.
            ss_ac_tokens = ASSUME_CORRECT_RE.findall(ver_vf)
            if len(ss_ac_tokens) != len(EXPECTED_SMALLSORT_ASSUME_CORRECT_SHAS):
                raise ValueError(
                    f"{ver_ss} has {len(ss_ac_tokens)} assume_correct tokens "
                    f"(expected exactly {len(EXPECTED_SMALLSORT_ASSUME_CORRECT_SHAS)})"
                )
            for fn_name, expected_sha in EXPECTED_SMALLSORT_ASSUME_CORRECT_SHAS.items():
                _, _, _, hdr, body = require_unique_fn(ver_fns, fn_name, ver_ss)
                if not ASSUME_CORRECT_RE.search(strip_comments_and_strings(hdr + body, keep_vf=True)):
                    raise ValueError(f"expected assume_correct on {fn_name} in {ver_ss}")
                # Check bridge body pin specifically before full-item pin so tamper diagnostics stay specific.
                if fn_name == "extend_both_halves__VeriFast_wrapper":
                    bridge_body_sha = sha256_str(body)
                    if bridge_body_sha != EXPECTED_EXTEND_BOTH_HALVES_BODY_SHA256:
                        raise ValueError(
                            f"extend_both_halves__VeriFast_wrapper body SHA-256 pin mismatch in {ver_ss}:\n"
                            f"  got:      {bridge_body_sha}\n"
                            f"  expected: {EXPECTED_EXTEND_BOTH_HALVES_BODY_SHA256}"
                        )
                got_sha = sha256_str(hdr + body)
                if got_sha != expected_sha:
                    raise ValueError(
                        f"wrapper {fn_name} SHA-256 pin mismatch in {ver_ss}:\n"
                        f"  got:      {got_sha}\n"
                        f"  expected: {expected_sha}"
                    )

            # Verify `extend_both_halves_steps__VeriFast_wrapper` uniqueness, zero-assume status,
            # SHA-256 pin, and byte-identical `req`/`ens` contract with `extend_both_halves__VeriFast_wrapper`.
            _, _, _, steps_hdr, steps_body = require_unique_fn(
                ver_fns, "extend_both_halves_steps__VeriFast_wrapper", ver_ss
            )
            steps_vf = strip_comments_and_strings(steps_hdr + steps_body, keep_vf=True)
            if ASSUME_CORRECT_RE.search(steps_vf):
                raise ValueError(
                    f"extend_both_halves_steps__VeriFast_wrapper must not use assume_correct in {ver_ss}"
                )
            if ASSUME_CALL_RE.search(steps_vf):
                raise ValueError(
                    f"extend_both_halves_steps__VeriFast_wrapper must not use assume(...) in {ver_ss}"
                )
            steps_sha = sha256_str(steps_hdr + steps_body)
            if steps_sha != EXPECTED_EXTEND_BOTH_HALVES_STEPS_SHA256:
                raise ValueError(
                    f"extend_both_halves_steps__VeriFast_wrapper SHA-256 pin mismatch in {ver_ss}:\n"
                    f"  got:      {steps_sha}\n"
                    f"  expected: {EXPECTED_EXTEND_BOTH_HALVES_STEPS_SHA256}"
                )
            _, _, _, bridge_hdr, _ = require_unique_fn(
                ver_fns, "extend_both_halves__VeriFast_wrapper", ver_ss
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
                raise ValueError(
                    f"contract mismatch between extend_both_halves_steps__VeriFast_wrapper "
                    f"and extend_both_halves__VeriFast_wrapper in {ver_ss}"
                )

            # Verify exact per-match multiset of all `\\bassume\\s*\\(` calls.
            ss_assume_calls = extract_assume_calls(ver_raw)
            for line_no, call in ss_assume_calls:
                if re.search(r"\bassume\s*\(\s*false\s*\)", call):
                    raise ValueError(f"disallowed assume(false) at {ver_ss}:{line_no}")
            ss_counter = Counter(call for _, call in ss_assume_calls)
            expected_ss = EXPECTED_ASSUME_CALLS[tree]["slice/sort/shared/smallsort.rs"]
            if ss_counter != expected_ss:
                raise ValueError(
                    f"unexpected assume(...) set in {ver_ss}:\n"
                    f"  got:      {dict(ss_counter)}\n"
                    f"  expected: {dict(expected_ss)}\n"
                    f"  matches:  {ss_assume_calls}"
                )

    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    print(
        "OK: insert_tail pin, all 24 assume_correct SHA-256 pins, extend_both_halves_steps pin/contract parity, and exact assume(...) allowlists verified."
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Challenge 8 SHA-256 pins and trust-boundary allowlists.")
    parser.add_argument(
        "proof_dir",
        nargs="?",
        default=str(pathlib.Path(__file__).resolve().parent),
        help="Path to verifast-proofs/core/slice/sort/shared/smallsort.rs",
    )
    parser.add_argument(
        "--library",
        default=None,
        help="Optional path to upstream library/core/src/slice/sort/shared/smallsort.rs for byte-identity check",
    )
    args = parser.parse_args()
    lib_path = pathlib.Path(args.library).resolve() if args.library else None
    return check_proof_dir(pathlib.Path(args.proof_dir).resolve(), lib_path)


if __name__ == "__main__":
    sys.exit(main())
