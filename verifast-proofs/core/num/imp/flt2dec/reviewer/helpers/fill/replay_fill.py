#!/usr/bin/env python3
"""Replay the source-normalized u8 fill leaf and its exact #850 call boundary."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
PROOF = Path("verifast-proofs/core/num/imp/flt2dec")
PUBLIC_COMMIT = "2f509e84cdfe180faf8e611ec154fe1a1f1a95fd"
ORIGINAL = "936348ef44b08eaf0f30b05953ee299c052233035b2eccf8cb7548aa805063a9"
VERIFIED = "fd1ff2f1b8990c6b15e9785f43048b3f0540ff50bb6e43eb93264e6c4604fd26"
SELECTION = "0b5bbe4dc7122a5d99fb1b073970b8dcb938dac7960e4bdfce3b68e99216c247"
MODEL = "513a717f0286d6673165e65783471c2e0ee5f52740d471c0923ee324e8a35b5b"
SPEC = Path("rust/std/lib.rsspec")
TRIPLE = "aarch64-unknown-linux-gnu"
HOST_TOOLCHAIN = Path("rustup/toolchains/nightly-2026-09-25-x86_64-unknown-linux-gnu")
CORE = HOST_TOOLCHAIN / "lib/rustlib" / TRIPLE / "lib/libcore-6bee545c019cdfef"
RUST_COMMIT = "f7575a9da8e4a4fca3b5668d5a2ea7476db44b3f"
FLAGS = ["--edition", "2024", "-C", "target-feature=-neon", "--target", TRIPLE,
         "-C", "panic=unwind", "-C", "debug-assertions=off", "-C", "overflow-checks=off"]
TOOLS = {"verifast", "refinement-checker", "vf-rust-mir-exporter", "libz3.so"}
SOURCES = {
    "fill_leaf.rs": "ffa23e028a0faaa6cc589382e76f3f4f0af36064174291c80eef927a3503eaf7",
    "fill_client.rs": "738f2e3c67ce3b847bbce7b72c0e312af87b56f9d5623cd892d6cf18a2337d53",
    "fill_native.rs": "c552a0b52bb69aa906768e23ff28148a1a450efc481e5642595003eae2769933",
}
SIG = "fn fill<'a>(self: &'a mut [T],value:T);"
LEAF_SIG = "fn ch28_spec_fill_leaf<'a>(s: &'a mut [u8], value: u8)"
ROUND = "correspondence::dependency_round_up::round_up"
FILL = "<[u8]>::fill"
SPEC_FILL = "<[u8] as core::slice::specialize::SpecFill<u8>>::spec_fill"
FUNC = re.compile(r"^; ([^\n]+)\n(?:; [^\n]*\n)*(define[^\n]*\{\n[\s\S]*?^\})", re.M)
SYM = re.compile(r"@([a-zA-Z0-9_.$-]+)\(")
NODE = re.compile(r"([!#])(\d+)")


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def pin(path, digest, label):
    need(path.is_file() and sha(path) == digest, f"Wrong {label} bytes")


def model_contract(data, signature):
    raw = signature.encode()
    need(data.count(raw) == 1, f"Expected exactly one {signature}")
    return [l.strip().decode("utf-8")
            for l in data[data.index(raw):].splitlines()[1:4]]


def match_leaf_to_import(data):
    lifted = model_contract(data, SIG)
    declared = model_contract((HERE / "fill_leaf.rs").read_bytes(), LEAF_SIG)
    concrete = [l.replace("typeid(T) == typeid(u8) &*& ", "")
                 .replace("<T>", "<u8>").replace("*T", "*u8")
                 .replace("self", "s").replace("?vs", "?input") for l in lifted]
    canonical = lambda lines: [re.sub(r"\s+", "", l) for l in lines]
    need(canonical(concrete) == canonical(declared), "Concrete u8 claim differs from checked leaf")
    return declared


def find(ir, name):
    matches = [f for n, f in FUNC.findall(ir) if n == name]
    need(len(matches) == 1, f"Missing or ambiguous LLVM function {name}")
    return matches[0]


def ir_name(f):
    m = SYM.search(f.splitlines()[0])
    need(m is not None, "Missing LLVM symbol")
    return m[1]


def body(f):
    return f.split("\n", 1)[1]


def calls(f):
    found = []
    for line in body(f).splitlines():
        if not line.lstrip().startswith(";") and re.search(r"\b(call|invoke)\b", line):
            m = SYM.search(line)
            if m:
                found.append((m[1], line.strip()))
    return found


def check_production_o0(ir):
    root = find(ir, ROUND)
    dispatch = find(ir, FILL)
    impl = find(ir, SPEC_FILL)
    live = [line for symbol, line in calls(root) if symbol == ir_name(dispatch)]
    need(len(live) == 2 and all(", i8 48)" in line for line in live),
         "Expected two actual round_up zero-fill method calls")
    edges = calls(dispatch)
    need(len(edges) == 1 and edges[0][0] == ir_name(impl) and
         "(ptr %self.0, i64 %self.1, i8 %value)" in edges[0][1],
         "Method dispatch no longer preserves native ptr/length/byte operands")
    need(calls(impl) == [("llvm.memset.p0.i64",
          "call void @llvm.memset.p0.i64(ptr align 1 %self.0, i8 %value, i64 %0, i1 false)")]
          and "%0 = mul i64 1, %self.1" in impl, "Specialization extent or byte write drift")
    return {"round_up_fill_calls": len(live), "fill_byte": 48, "alignment": 1}, body(impl)


def llvm_nodes(ir):
    values = {("!", n): x for n, x in re.findall(r"^!(\d+) = (.+)$", ir, re.M)}
    values.update({("#", n): x for n, x in re.findall(r"^attributes #(\d+) = (.+)$", ir, re.M)})
    return values


def check_leaf_o2(native, normalized):
    a = find(native, "fill_bridge::native_fill_route")
    b = find(normalized, "fill_bridge::ch28_spec_fill_leaf")
    sym_a, sym_b = ir_name(a), ir_name(b)
    a = a.replace("@" + sym_a + "(", "@" + sym_b + "(", 1)
    normalized_call = ("llvm.memset.p0.i64",
        "tail call void @llvm.memset.p0.i64(ptr nonnull align 1 %s.0, i8 %value, i64 %s.1, i1 false)")
    need(calls(b) == [normalized_call], "Normalized leaf did not use exact pointer/byte/extent")
    left, right = llvm_nodes(native), llvm_nodes(normalized)
    for fn, symbol, values in ((a, sym_a, left), (b, sym_b, right)):
        guid = re.search(r"!guid !(\d+) \{$", fn.splitlines()[0])
        need(guid is not None, "Function GUID missing")
        # LLVM's GlobalValue GUID is the low 64 bits of MD5(symbol).
        # Check both: this exception removes only name-derived metadata.
        n = int.from_bytes(hashlib.md5(symbol.encode(), usedforsecurity=False).digest()[:8], "little")
        key = ("!", guid[1])
        need(values.get(key) == f"!{{i64 {n}}}", "Function GUID not derived from source symbol")
        values[key] = "!{i64 <symbol-guid>}"
    fw, rev, seen = {}, {}, []

    def relate(x, y):
        need(NODE.sub(r"\g<1>N", x) == NODE.sub(r"\g<1>N", y), "Non-renaming O2 IR difference")
        for u, v in zip(NODE.findall(x), NODE.findall(y), strict=True):
            need(u[0] == v[0] and fw.get(u, v) == v and rev.get(v, u) == u,
                 "O2 LLVM metadata/attribute IDs do not form a bijection")
            if u not in fw:
                fw[u], rev[v] = v, u
                seen.append((u, v))

    relate(a, b)
    for pattern in (r"^target (?:datalayout|triple) = .+$", r"^declare void @llvm\.memset\.p0\.i64\(.+$"):
        aa, bb = re.findall(pattern, native, re.M), re.findall(pattern, normalized, re.M)
        need(len(aa) == len(bb) and len(aa) == (2 if "target" in pattern else 1),
             "Missing exact target fields or intrinsic declaration")
        for u, v in zip(aa, bb, strict=True):
            relate(u, v)
    while seen:
        u, v = seen.pop()
        need(u in left and v in right, "Missing reachable LLVM node")
        relate(left[u], right[v])
    return {"function_and_reached_nodes_equal": True,
            "allowed_differences": "function symbol, verified symbol-derived GUID, node IDs",
            "reached_metadata": sum(k[0] == "!" for k in fw),
            "reached_attribute_groups": sum(k[0] == "#" for k in fw),
            "memset_pointer_byte_length_exact": True}


def environment(compiler):
    env = os.environ.copy()
    for key in ("CAMLRUNPARAM", "CAML_LD_LIBRARY_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTC_BOOTSTRAP", "RUST_TARGET_PATH",
                "LD_PRELOAD", "LD_AUDIT"):
        env.pop(key, None)
    libs = (compiler / "vfdeps-adf88dc/lib", compiler / HOST_TOOLCHAIN / "lib")
    env.update(RUSTUP_TOOLCHAIN="nightly-2026-09-25", RUSTUP_AUTO_INSTALL="0",
               CARGO_NET_OFFLINE="true", CARGO_HOME=str(compiler / "cargo"),
               RUSTUP_HOME=str(compiler / "rustup"), OCAMLRUNPARAM="o=50,v=0x400",
               LD_LIBRARY_PATH=os.pathsep.join(map(str, libs)),
               PATH=str(compiler / "cargo/bin") + os.pathsep + os.defpath)
    return env


def capture(cmd, work, env):
    result = subprocess.run(list(map(str, cmd)), env=env, cwd=work, capture_output=True,
                            check=False, timeout=180)
    (work / "stdout.txt").write_bytes(result.stdout)
    (work / "stderr.txt").write_bytes(result.stderr)
    return result.returncode, result.stdout.decode("utf-8", "replace"), result.stderr.decode("utf-8", "replace")


def verify(runtime, source, work, env, statements=None, error_pattern=None):
    work.mkdir()
    code, stdout, stderr = capture([runtime / "verifast", "-wrapping_arithmetic",
        "-rustc_args", " ".join(FLAGS), "-allow_dead_code", source], work, env)
    if statements is not None:
        statement_line = f"0 errors found ({statements} statements verified)"
        need(code == 0 and statement_line in stdout, f"Unexpected positive result: {work.name}")
        return {"exit": code, "verified_statements": statements}
    need(code == 1 and "0 errors found" not in stdout and re.search(error_pattern, stdout + "\n" + stderr, re.I),
         f"Unexpected negative diagnostic: {work.name}")
    return {"exit": code, "expected_diagnostic": error_pattern, "changed_execution": False}


def compile_ir(rustc, source, work, env, crate, opt):
    work.mkdir()
    code, _, _ = capture([rustc, source, "--crate-name", crate, "--crate-type=lib",
                          "--emit=llvm-ir=unit.ll,dep-info=unit.d", "-Zbinary-dep-depinfo",
                          "-C", "codegen-units=1", "-C", "link-dead-code", f"-Copt-level={opt}",
                          *FLAGS], work, env)
    need(code == 0 and (work / "unit.ll").is_file(), f"Compilation failed: {work.name}")
    need("libcore-6bee545c019cdfef.rmeta" in (work / "unit.d").read_text(),
         f"Wrong actual libcore metadata in {work.name}")
    return (work / "unit.ll").read_text()


def prepare_negative(runtime, model, directory, from_text, to_text):
    # Copy before making the one intentional proof-contract change. No Rust is
    # modified or run, and the original source/spec/tool files are not changed.
    shutil.copytree(runtime, directory)
    target = directory / SPEC
    start = model.index(SIG.encode())
    end = model.index(b"\n", model.index(b"on_unwind_ens", start))
    region = model[start:end]
    a, b = from_text.encode(), to_text.encode()
    need(region.count(a) == 1 and b not in region, "Negative delta not unique inside fill contract")
    changed = region.replace(a, b)
    need(changed.replace(b, a) == region, "Negative delta not reversible")
    target.write_bytes(model[:start] + changed + model[end:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, required=True,
                        help="read-only #850 checkout root, including its proof tree")
    parser.add_argument("--runtime", type=Path, help="source-built gate runtime directory")
    parser.add_argument("--compiler", type=Path, help="gate provisioner's selected_compiler directory")
    parser.add_argument("--out", type=Path, help="new directory outside input trees; scratch logs and receipt")
    parser.add_argument("--check-source-only", action="store_true", help="check exact source/model/contract pins only")
    args = parser.parse_args()
    proof = args.checkout.resolve() / PROOF
    selected_file = proof / "strict-native-selection.json"
    pin(selected_file, SELECTION, "public selected profile")
    pin(proof / "original/lib.rs", ORIGINAL, "public original source")
    pin(proof / "verified/lib.rs", VERIFIED, "public annotated source")
    for p, digest in SOURCES.items():
        pin(HERE / p, digest, p)
    pin(proof / "runtime-models" / SPEC, MODEL, "public model")
    contract = match_leaf_to_import((proof / "runtime-models" / SPEC).read_bytes())
    initial = {"reference_public_commit": PUBLIC_COMMIT, "selection_sha256": SELECTION,
               "contract": contract, "sources_sha256": SOURCES}
    if args.check_source_only:
        print(json.dumps({**initial, "status": "PASS_FILL_SOURCE_AND_CONTRACT_PINS_ONLY"}, indent=2))
        return
    if args.runtime is None or args.compiler is None or args.out is None:
        parser.error("--runtime, --compiler and --out are required for full replay")
    runtime, compiler, out = (x.resolve() for x in (args.runtime, args.compiler, args.out))
    need(os.name == "posix" and os.geteuid() != 0, "Replay requires a non-root Linux user")
    need(re.findall(r"^\s*(\w+):", Path("/proc/net/dev").read_text(), re.M) == ["lo"],
         "Replay requires a loopback-only network namespace")
    need(not out.exists() and not any(out.is_relative_to(p) for p in (args.checkout.resolve(), runtime, compiler, HERE)),
         "Use a fresh output directory outside every input tree")
    selected = json.loads(selected_file.read_bytes())
    gate = json.loads((runtime.parent / "RECEIPT.json").read_bytes())
    need(gate.get("status") == "PASS_STRICT_5857_COMPARATOR_SOURCE13_ROUND11_PLUS2" and
         gate.get("selected_selection_sha256") == SELECTION and
         gate.get("script_sha256") == sha(proof / "ci/public-source-v6/strict_offline_gate.py"),
         "Wrong clean public-gate receipt")
    binary_pins = gate["tool_binary_sha256"]
    need(set(binary_pins) == TOOLS, "Unexpected public-gate runtime tools")
    runtime_pins = {**binary_pins, **selected["runtime_model_files_sha256"]}
    need({p.relative_to(runtime).as_posix() for p in runtime.rglob("*") if p.is_file()} == set(runtime_pins),
         "Unexpected files in supplied runtime")
    for p, digest in runtime_pins.items():
        pin(runtime / p, digest, p)
    compiler_files = (HOST_TOOLCHAIN / "bin/rustc", CORE.with_suffix(".rmeta"), CORE.with_suffix(".rlib"),
        HOST_TOOLCHAIN / "lib/libLLVM-23-rust-1.100.0-nightly.so",
        HOST_TOOLCHAIN / "lib/libLLVM.so.23.1-rust-1.100.0-nightly",
        HOST_TOOLCHAIN / "lib/librustc_driver-d58e90066811bb5c.so", Path("vfdeps-adf88dc/lib/libz3.so"))
    for relative in compiler_files:
        pin(compiler / relative, selected["toolchain_files_sha256"][relative.as_posix()], relative.as_posix())
    model = (runtime / SPEC).read_bytes()
    need(model == (proof / "runtime-models" / SPEC).read_bytes(), "Runtime fill model differs from checkout")
    rustc = compiler / HOST_TOOLCHAIN / "bin/rustc"
    env = environment(compiler)
    out.mkdir(parents=True)
    version_work = out / "compiler"
    version_work.mkdir()
    code, version, _ = capture([rustc, "-Vv"], version_work, env)
    need(code == 0 and f"commit-hash: {RUST_COMMIT}" in version, "Compiler version drift")
    runs = {
        "leaf": verify(runtime, HERE / "fill_leaf.rs", out / "leaf_proof", env, statements=58),
        "caller_clients": verify(runtime, HERE / "fill_client.rs", out / "client_proof", env, statements=65),
    }
    no_unwind = out / "negative_may_unwind_runtime"
    prepare_negative(runtime, model, no_unwind, "on_unwind_ens false;",
        "on_unwind_ens thread_token(t) &*& (self as *T)[..self.len()] |-> ?unwind_values;")
    runs["missing_no_unwind"] = verify(no_unwind, HERE / "fill_client.rs", out / "negative_may_unwind",
        env, error_pattern=r"fill_client\.rs\(25,\d+-\d+\): error: Cannot prove condition\. \(Cannot prove false\.\)")
    no_repeat = out / "negative_no_repeat_runtime"
    prepare_negative(runtime, model, no_repeat, "repeat(nat_of_int(self.len()),value)", "?ws")
    runs["missing_exact_repeat"] = verify(no_repeat, HERE / "fill_client.rs", out / "negative_no_repeat",
        env, error_pattern=r"fill_client\.rs\(24,\d+-\d+\): error: Cannot prove ws == repeat")
    native_o0, specs = {}, []
    for role, name in (("original", "original"), ("verified", "verified")):
        text = compile_ir(rustc, proof / f"{name}/lib.rs", out / f"{role}_o0", env, "correspondence", 0)
        observation, spec = check_production_o0(text)
        native_o0[role] = observation
        specs.append(spec)
    need(specs[0] == specs[1], "Specialized native fill bodies differ across selected CH28 units")
    native = compile_ir(rustc, HERE / "fill_native.rs", out / "native_o2", env, "fill_bridge", 2)
    normalized = compile_ir(rustc, HERE / "fill_leaf.rs", out / "normalized_o2", env, "fill_bridge", 2)
    opt_check = check_leaf_o2(native, normalized)
    for p, digest in runtime_pins.items():
        pin(runtime / p, digest, f"post-run runtime {p}")
    result = {**initial, "status": "PASS_PUBLIC_FILL_LEAF_AND_SELECTED_NATIVE_BRIDGE",
              "rustc_commit": RUST_COMMIT, "profile": FLAGS, "runs": runs, "native_O0": native_o0,
              "leaf_O2": opt_check, "runtime_tool_sha256": binary_pins, "checked_runtime_files": len(runtime_pins),
              "boundary": "Checked contract client and normalized leaf; native compilation only; "
                          "the import lift depends on scoped LLVM comparison, stock modeled write_bytes, "
                          "array conversion, and the modeled Rust slice validity/provenance."}
    receipt = json.dumps(result, indent=2, sort_keys=True) + "\n"
    (out / "RECEIPT.json").write_text(receipt, encoding="utf-8")
    print(receipt, end="")


if __name__ == "__main__":
    main()
