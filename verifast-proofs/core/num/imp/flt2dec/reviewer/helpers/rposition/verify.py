#!/usr/bin/env python3
"""Replay captured native arithmetic and optional Lean; never execute target Rust."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HEAD = "2f509e84cdfe180faf8e611ec154fe1a1f1a95fd"
BASE = "verifast-proofs/core/num/imp/flt2dec"
SOURCE = {
    "original": ("original/lib.rs", "936348ef44b08eaf0f30b05953ee299c052233035b2eccf8cb7548aa805063a9"),
    "candidate": ("verified/lib.rs", "fd1ff2f1b8990c6b15e9785f43048b3f0540ff50bb6e43eb93264e6c4604fd26"),
    "model": ("runtime-models/rust/std/lib.rsspec", "513a717f0286d6673165e65783471c2e0ee5f52740d471c0923ee324e8a35b5b"),
}
CALLER = "correspondence::dependency_round_up::round_up"
CLOSURE = CALLER + "::{closure#0}"
ITER = "<core::slice::iter::Iter<u8> as core::iter::traits::iterator::Iterator>::rposition::<" + CLOSURE + ">"
BACK = "<core::slice::iter::Iter<u8> as core::iter::traits::double_ended::DoubleEndedIterator>::next_back"
RE_FN = re.compile(r"^; ([^\n]+)\n(define[^\n]*\{\n[\s\S]*?^\})", re.M)
NAMES = ("without_iter_length", "without_reported_index", "beyond_baseline")
LEAN_FILES = ("ArbitraryCallback.lean", "ReverseScan.lean", "ExactCallbackBridge.lean")


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def need(text, *fragments):
    for f in fragments:
        require(f in text, "missing IR anchor: " + f)


def symbol(text):
    return re.search(r"(@[\w.$-]+)\(", text.splitlines()[0])[1]


def check_native(data):
    expected = {f"{opt}_{role}" for opt in ("o0", "o2") for role in ("original", "candidate")}
    require(set(data["captures"]) == expected, "four native captures required")
    results = {}
    for name in sorted(expected):
        blob = (HERE / "native" / (name + "_extract.ll")).read_bytes()
        require(sha(blob) == data["captures"][name]["extract_sha256"], "native extract hash: " + name)
        ir = blob.decode("utf-8")
        functions = dict(RE_FN.findall(ir))
        if name.startswith("o0"):
            require(set(functions) == {ITER, BACK, CLOSURE}, "unexpected O0 function set")
            r, n, c = (functions[v] for v in (ITER, BACK, CLOSURE))
            need(r, "%3 = sub nuw i64 %1, %2", "%4 = udiv exact i64 %3, 1",
                 "store i64 %5, ptr %i", "call ptr " + symbol(n),
                 "%9 = icmp eq i64 %8, 0", "br i1 %10, label %bb6, label %bb10",
                 "%12 = sub i64 %11, 1", "call zeroext i1 " + symbol(c),
                 "%cond = icmp ult i64 %_16, %16", "store i64 1, ptr %_0")
            need(n, "%1 = icmp eq ptr %_11, %_6", "br i1 %4, label %bb4, label %bb5",
                 "store ptr null, ptr %_0", "%_23 = getelementptr inbounds i8, ptr %_24, i64 -1",
                 "store ptr %6, ptr %self2")
            decl = re.search(r"; None initializer\n(@anon\.[a-f\d]+\.0) = [^\n]+", ir)
            require(decl and f"load i64, ptr {decl[1]}" in r, "unbound O0 initializer")
            need(decl[0], "<{ [8 x i8] zeroinitializer, [8 x i8] undef }>")
            arg = re.search(r"\(ptr %_1, ptr (%\w+)\)", c.splitlines()[0])[1]
            require(re.search(r"(%\w+) = load i8, ptr " + re.escape(arg) +
                              r", align 1\n  %_0 = icmp ne i8 \1, 57\n  ret i1 %_0", c), "wrong O0 predicate relation")
        else:
            require(set(functions) == {ITER, CALLER}, "unexpected O2 function set")
            r, inline = (functions[v] for v in (ITER, CALLER))
            need(r, "%3 = sub nuw i64 %1, %2", "%4 = icmp eq ptr %subtracted, %_6",
                 "br i1 %4, label %bb11, label %bb6",
                 "%5 = icmp eq ptr %subtracted, %_23.i", "br i1 %5, label %bb11.loopexit, label %bb6",
                 "%i.sroa.0.08 = phi i64 [ %6, %bb4 ], [ %3, %start ]",
                 "%_6.i67 = phi ptr [ %_23.i, %bb4 ], [ %_6, %start ]",
                 "%_23.i = getelementptr inbounds i8, ptr %_6.i67, i64 -1",
                 "%6 = add i64 %i.sroa.0.08, -1", "br i1 %_0.i.not, label %bb4, label %bb8",
                 "%cond = icmp ult i64 %6, %3", "llvm.assume(i1 %cond)",
                 "phi i64 [ %6, %bb8 ], [ undef, %start ], [ undef, %bb11.loopexit ]",
                 "phi i64 [ 1, %bb8 ], [ 0, %start ], [ 0, %bb11.loopexit ]")
            require(re.search(r"(%[\w.]+) = load i8, ptr %_23.i, [^\n]+\n  %_0.i.not = icmp eq i8 \1, 57", r),
                    "wrong O2 predicate relation")
            need(inline, "range(i64 0, -9223372036854775808)", "%cond = icmp eq i64 %d.1, 0",
                 "%_16 = getelementptr inbounds nuw i8, ptr %d.0, i64 %d.1",
                 "phi i64 [ %d.1, %bb6.i.lr.ph ], [ %1, %bb4.i ]",
                 "phi ptr [ %_16, %bb6.i.lr.ph ], [ %_23.i.i, %bb4.i ]",
                 "%_23.i.i = getelementptr inbounds i8, ptr %_6.i6.i18, i64 -1",
                 "%1 = add nsw i64 %i.sroa.0.0.i19, -1",
                 "%cond.i = icmp ult i64 %1, %d.1", "llvm.assume(i1 %cond.i)",
                 "%_23 = sub nuw nsw i64 %d.1, %i.sroa.0.0.i19")
            empty = re.search(r"%cond = icmp eq i64 %d.1, 0\n  br i1 %cond, label %(bb\d+), label %bb6.i.lr.ph",
                              inline)[1]
            out_block = re.search(r"^" + empty + r":.*\n((?:  [^\n]+\n)+)", inline, re.M)[1]
            need(out_block, "phi i1 [ true, %start ]", "phi i8 [ 49, %start ]", "ret { i1, i8 }")
        results[name] = sha(blob)
    return results


def check_bv64():
    try:
        import z3
    except ImportError as error:
        raise RuntimeError("The BV64 lane requires the z3-solver Python bindings") from error
    base, initial_end, end, i = z3.BitVecs("base initial_end current_end phi_i", 64)
    zero = z3.BitVecVal(0, 64)
    max_signed = z3.BitVecVal((1 << 63) - 1, 64)
    n = initial_end - base
    j = i - 1
    end_next = end - 1
    # Numeric representation premise, not a derivation of Rust provenance.
    common = [base != zero, z3.ULE(base, initial_end),
              z3.ULE(base, end), z3.ULE(end, initial_end), i == end - base]
    enter = [*common, end != base]
    inlined = [*enter, z3.ULE(n, max_signed)]
    tail = n - i
    obligations = {
        "initial_phi_and_nuw_distance": (
            common, z3.And(base + n == initial_end, z3.UGE(initial_end, base),
                           z3.Implies(initial_end != base, n != zero))),
        "empty_end_is_zero_count": (
            [*common, end == base], i == zero),
        "positive_decrement_and_unsigned_assume": (
            enter, z3.And(i != zero, z3.ULT(j, n), j == end_next - base)),
        "positive_predecessor_cannot_be_null_sentinel": (
            enter, z3.And(end_next != zero, z3.ULE(base, end_next), z3.ULT(end_next, initial_end))),
        "skip_phi_or_empty_exit": (
            enter, z3.And(z3.Implies(end_next == base, j == zero),
                          z3.Implies(end_next != base, z3.UGT(j, zero)),
                          j == end_next - base, z3.ULE(base, end_next), z3.ULT(end_next, initial_end))),
        "inlined_signed_decrement_and_suffix": (
            inlined, z3.And(i > 0, j >= 0, z3.ULT(j, n), i == j + 1,
                            z3.ULE(i,n), z3.ULE(tail, max_signed), tail >= 0, i + tail == n,
                            base + i == end, end + tail == initial_end)),
    }
    results = {}
    for name, (premises, conclusion) in obligations.items():
        s = z3.Solver()
        s.set(timeout=20_000)
        s.add(*premises)
        require(s.check() == z3.sat, f"vacuous or indeterminate premises for {name}")
        s.add(z3.Not(conclusion))
        require(s.check() == z3.unsat, f"countermodel or timeout for {name}")
        results[name] = "SAT premises; UNSAT negation"
    return {"z3_version": z3.get_version_string(), "cuts": results}


def check_lean(data, lean):
    pins = data["lean"]["files_sha256"]
    require(set(pins) == set(LEAN_FILES), "Lean source membership")
    for name in LEAN_FILES:
        require(sha((HERE / "lean" / name).read_bytes()) == pins[name], f"Lean file hash: {name}")
    if lean is None:
        return {"sources": 3, "kernel_replayed": False}
    lean = shutil.which(lean)
    require(lean is not None, "Lean executable not found")
    lean = str(Path(lean).resolve())
    version = subprocess.check_output([lean, "--version"], encoding="utf-8", timeout=15).strip()
    require(f"version {data['lean']['version']}," in version and data["lean"]["commit"] in version,
            "expected the pinned Lean release/commit")
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    expectations = (
        ("ArbitraryCallback.lean", {"any_u8_callback", "first_visited_can_match"}),
        ("ReverseScan.lean", {"round_up_reverse_search", "pre_dec_end_obligations",
                              "checked_tail_extent", "pinned_model_and_cursor_result_agree"}),
        ("ExactCallbackBridge.lean", {"exact_callback_agrees", "actual_callback_result",
                                      "fixed_predicate_witness_is_necessary"}),
    )
    checked = {}
    with tempfile.TemporaryDirectory(prefix="ch28-rposition-lean-") as raw:
        work = Path(raw)
        for name, wanted in expectations:
            shutil.copyfile(HERE / "lean" / name, work / name)
            run = subprocess.run([lean, "-o", str(Path(name).with_suffix(".olean")), name],
                                 cwd=work, env={**os.environ, "LEAN_PATH": str(work)},
                                 encoding="utf-8", errors="replace", capture_output=True, timeout=60)
            require(run.returncode == 0 and not run.stderr,
                    f"Lean rejected {name}: {run.stdout}\n{run.stderr}")
            lines = run.stdout.splitlines()
            keys = set()
            for line in lines:
                m = re.fullmatch(r"'([\w.]+)' depends on axioms: \[(.*)\]", line)
                require(m and set(filter(None, m[2].split(", "))) <= allowed_axioms,
                        f"unexpected Lean axiom/report: {line}")
                keys.add(m[1].split(".")[-1])
            require(wanted <= keys, f"missing Lean theorem reports: {wanted-keys}")
            checked[name] = len(keys)
    return {"sources": 3, "kernel_replayed": True, "release": data["lean"]["version"], "axiom_reports": checked}


def check_model_observations(data, checkout=None):
    d = data["captured_local_model_checks"]
    require(d["baseline"] == {"statements": 5857, "strict_source_comparator_exit": 0, "verifier_exit": 0},
            "historical positive receipt endpoint mismatch")
    require(set(d["negative_controls"]) == set(NAMES), "historical negative control membership")
    expect = {
        "without_iter_length": (7012, "Cannot prove condition. (Cannot prove i0 < ptr_len(d).)"),
        "without_reported_index": (7012, "Cannot prove condition. (Cannot prove i < ptr_len(d).)"),
        "beyond_baseline": (7127, "Assertion might not hold. (Cannot prove 0_ < (ptr_len(d) - 1).)"),
    }
    require(data["source_sha256"] == {k: v[1] for k, v in SOURCE.items()}, "exact #850 input hash metadata")
    for name, (line, diag) in expect.items():
        x = d["negative_controls"][name]
        require((x["exit"], x["line"], x["diagnostic"]) == (1, line, diag), f"historical control endpoint {name}")
    status = {"historical_positive_replay": "captured", "historical_negative_replays": 3,
              "verifast_rerun": False, "checkout_and_ablation_inputs_reconstructed": False}
    if checkout is None:
        return status
    blobs = {}
    for key, (name, pin) in SOURCE.items():
        data_file = checkout / BASE / name
        blob = data_file.read_bytes()
        require(sha(blob) == pin, f"checkout file hash differs from #850: {name}")
        blobs[key] = blob
    for name, pin in data["lean"]["files_sha256"].items():
        require(sha((checkout / BASE / "certificates" / name).read_bytes()) == pin,
                f"checkout certificate differs from #850: {name}")
    proof, model = blobs["candidate"], blobs["model"]

    def once(body, old, new):
        require(body.count(old) == 1, f"ambiguous ablation anchor: {old!r}")
        return body.replace(old, new)

    iter_length = b" &*& if typeid(T) == typeid(u8) { ch28_reverse_count::<'a,T>(result) == self.len() } else { true }"
    result_bound = (b" &*& if typeid(T) == typeid(u8) { match result { Option::None => true, "
                    b"Option::Some(i) => i < ch28_reverse_count::<'a,T>(old_iter) } } else { true }")
    variants = {
        "without_iter_length": (proof, once(model, iter_length, b"")),
        "without_reported_index": (proof, once(model, result_bound, b"")),
        "beyond_baseline": (once(proof, b"//@ assert i < d.len();", b"//@ assert i < d.len() - 1;"), model),
    }
    for name in NAMES:
        s, m = variants[name]
        x = d["negative_controls"][name]
        require((sha(s), sha(m)) == (x["source_sha256"], x["model_sha256"]),
                f"{name}: reconstructed ablation bytes do not match captured receipt")
    status["checkout_and_ablation_inputs_reconstructed"] = True
    return status


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", metavar="LEAN", help="Lean 4.34.1 executable; omit for Z3-only replay")
    p.add_argument("--checkout", type=Path, help="optional checkout of the exact PR head for input/ablation checks")
    args = p.parse_args()
    data = json.loads((HERE / "observations.json").read_bytes())
    require(data["schema"] == "ch28.rposition-review-observations.v1" and data["public_head"] == HEAD,
            "unexpected observation schema or public commit")
    result = {
        "public_head": HEAD,
        "native_extract_hash_and_structure": check_native(data),
        "arithmetic_replay": check_bv64(),
        "lean": check_lean(data, args.lean),
        "model_observations": check_model_observations(data, args.checkout),
        "compiler_rerun": False,
        "target_program_executed": False,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
