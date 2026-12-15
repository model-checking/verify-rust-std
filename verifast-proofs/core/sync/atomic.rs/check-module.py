#!/usr/bin/env python3
"""Coverage, clients and negative controls for the Challenge 7 module proof.

Run after verify.sh, with the patched `verifast` and `refinement-checker` on
PATH. The script checks three things:

1. Every Challenge 7 constructor and unsafe helper is reported as verified in
   the module, on both targets, including every expansion of `atomic_int!`.
2. The module's contracts compose: clients appended to the module create an
   `AtomicBool` with `from_ptr` and pass its Boolean slot and a Boolean
   operand to the actual `atomic_and`, `atomic_or` and `atomic_xor` helpers,
   once through the original pointer and once through the pointer that the
   returned reference yields, as `AtomicBool::fetch_and` does. The second
   needs the VeriFast premise `ref_origin(ptr) == ptr`; a control shows that
   it fails without it.
3. Weakening the proof in a way that would admit undefined behavior makes
   verification (or refinement checking) fail with the expected diagnostic.
   These controls run on the default target, x86-64.
"""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FLAGS = "--edition=2024 --crate-type=lib"
TARGETS = {
    "x86_64-unknown-linux-gnu": [],
    # AtomicI128 and AtomicU128 exist only on targets with 128-bit atomics.
    "aarch64-unknown-linux-gnu": ["i128", "u128"],
}
CONSTRUCTORS = ["bool", "*mut T", "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64",
                "isize", "usize"]
HELPERS = ["atomic_store", "atomic_load", "atomic_swap", "atomic_add", "atomic_sub",
           "atomic_compare_exchange", "atomic_compare_exchange_weak", "atomic_and",
           "atomic_nand", "atomic_or", "atomic_xor", "atomic_max", "atomic_min",
           "atomic_umax", "atomic_umin"]


CLIENT = """


// A client of the module: an AtomicBool created by from_ptr reaches the actual
// bitwise helpers, as in AtomicBool::fetch_and, fetch_or and fetch_xor, with its
// Boolean slot and a Boolean operand.
unsafe fn challenge_7_bool_bitwise_client<'a>(ptr: *mut bool, val: bool, order: Ordering) -> bool
/*@
req atomic_mask(MaskTop) &*& [?q]lifetime_token('a) &*& thread_token(currentThread) &*& *ptr |-> ?value &*&
    ptr as usize % std::mem::align_of::<AtomicBool>() == 0;
@*/
/*@
ens atomic_mask(MaskTop) &*& [q]lifetime_token('a) &*& thread_token(currentThread) &*&
    borrow_end_token('a, initialized(ptr));
@*/
{
    //@ close exists::<bool>(true);
    let _atomic = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(ptr) };
    let byte = ptr as *mut u8;
    //@ open_frac_borrow_m('a, atomic_slot(byte, std::intrinsics::atomic_bool_byte), q);
    //@ open [?f]atomic_slot::<u8>(byte, std::intrinsics::atomic_bool_byte)();
    //@ std::intrinsics::atomic_bool_byte_at_u8();
    // Each helper returns the previous byte, which the slot invariant keeps 0 or 1.
    let a = unsafe { atomic_and(byte, val as u8, order) };
    //@ assert a == 0 || a == 1;
    let o = unsafe { atomic_or(byte, val as u8, order) };
    //@ assert o == 0 || o == 1;
    let x = unsafe { atomic_xor(byte, val as u8, order) };
    //@ assert x == 0 || x == 1;
    //@ close [f]atomic_slot::<u8>(byte, std::intrinsics::atomic_bool_byte)();
    //@ close_frac_borrow_m(f, atomic_slot(byte, std::intrinsics::atomic_bool_byte));
    a != 0 && o != 0 && x != 0
}

// The same client, with the storage pointer obtained from the returned reference
// as in AtomicBool::fetch_and, fetch_or and fetch_xor (`self.v.get().cast::<u8>()`).
// VeriFast models that pointer as `ref_origin` of the reference, which equals
// `ref_origin(ptr)`. The atomic slot is keyed on `ptr`, so this client needs the
// premise `ref_origin(ptr) == ptr`, which VeriFast's own AtomicBool::from_ptr
// example also assumes; VeriFast cannot derive it, even for a local's address.
unsafe fn challenge_7_bool_receiver_client<'a>(ptr: *mut bool, val: bool, order: Ordering) -> bool
/*@
req atomic_mask(MaskTop) &*& [?q]lifetime_token('a) &*& thread_token(currentThread) &*& *ptr |-> ?value &*&
    ptr as usize % std::mem::align_of::<AtomicBool>() == 0 &*& ref_origin(ptr) == ptr;
@*/
/*@
ens atomic_mask(MaskTop) &*& [q]lifetime_token('a) &*& thread_token(currentThread) &*&
    borrow_end_token('a, initialized(ptr));
@*/
{
    //@ close exists::<bool>(true);
    let atomic = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(ptr) };
    //@ open_frac_borrow_m('a, atomic_slot(ptr as *u8, std::intrinsics::atomic_bool_byte), q);
    //@ open [?f]atomic_slot::<u8>(ptr as *u8, std::intrinsics::atomic_bool_byte)();
    //@ std::intrinsics::atomic_bool_byte_at_u8();
    let a = unsafe { atomic_and(atomic.v.get().cast::<u8>(), val as u8, order) };
    //@ assert a == 0 || a == 1;
    let o = unsafe { atomic_or(atomic.v.get().cast::<u8>(), val as u8, order) };
    //@ assert o == 0 || o == 1;
    let x = unsafe { atomic_xor(atomic.v.get().cast::<u8>(), val as u8, order) };
    //@ assert x == 0 || x == 1;
    //@ close [f]atomic_slot::<u8>(ptr as *u8, std::intrinsics::atomic_bool_byte)();
    //@ close_frac_borrow_m(f, atomic_slot(ptr as *u8, std::intrinsics::atomic_bool_byte));
    a != 0 && o != 0 && x != 0
}
"""


def verifast(cwd, target="x86_64-unknown-linux-gnu"):
    return ["verifast", "-verbose", "1", "-skip_specless_fns",
            "-rustc_args", f"{FLAGS} --target {target}", "verified/lib.rs"]


def run(command, cwd):
    result = subprocess.run(command, capture_output=True, text=True, cwd=cwd)
    return result.returncode, result.stdout + result.stderr


def check_coverage():
    for target, extra in TARGETS.items():
        status, output = run(verifast(HERE, target), HERE)
        expected = [f"atomic::Atomic::<{ty}>::from_ptr" for ty in CONSTRUCTORS + extra]
        expected += [f"atomic::{name}" for name in HELPERS]
        missing = [f for f in expected if f"Verifying function '{f}'" not in output]
        if status or "0 errors found" not in output or missing:
            sys.exit(f"{target}: module proof incomplete, missing {missing}\n{output[-2000:]}")
        print(f"{target}: {len(expected)} Challenge 7 functions verified")


def check_client():
    with tempfile.TemporaryDirectory(prefix="atomic-client-") as directory:
        work = Path(directory)
        for side in ("original", "verified"):
            shutil.copytree(HERE / side, work / side)
        with open(work / "verified/atomic.rs", "a") as module:
            module.write(CLIENT)
        for target in TARGETS:
            status, output = run(verifast(work, target), work)
            clients = ("challenge_7_bool_bitwise_client", "challenge_7_bool_receiver_client")
            if status or "0 errors found" not in output or any(
                    f"Verifying function 'atomic::{client}'" not in output for client in clients):
                sys.exit(f"{target}: the AtomicBool bitwise clients failed\n{output[-2000:]}")
            print(f"{target}: the AtomicBool bitwise clients verified (original pointer and receiver)")


# (name, occurrence, old, new, command, expected diagnostic). The controls run
# on the module with the client appended. The occurrence "macro" mutates the
# first match inside `atomic_int!`, "all" every match; None requires a unique match.
STORE_KEEP = "[f]std::intrinsics::atomic_points_to(dst, 1, valid)"
STORE = ("[?f]std::intrinsics::atomic_points_to(dst, 1, ?valid) &*& valid(val) == true;\n"
         f"//@ ens thread_token(currentThread) &*& {STORE_KEEP};\n"
         f"//@ on_unwind_ens thread_token(currentThread) &*& {STORE_KEEP};")
LOAD = ("//@ req thread_token(currentThread) &*& [?f]std::intrinsics::atomic_points_to(dst, 1, ?valid);\n"
        "//@ ens thread_token(currentThread) &*& [f]std::intrinsics::atomic_points_to(dst, 1, valid) &*& valid(result) == true;\n"
        "//@ on_unwind_ens thread_token(currentThread) &*& [f]std::intrinsics::atomic_points_to(dst, 1, valid);")
BITWISE = ("const unsafe fn atomic_{op}<T: Copy, U: Copy>(dst: *mut T, val: U, order: Ordering) -> T\n"
           "//@ req thread_token(currentThread) &*& [?f]std::intrinsics::atomic_points_to(dst, 1, ?valid) &*& "
           "std::intrinsics::atomic_bitwise_allowed(valid, val) == true;\n"
           "//@ ens thread_token(currentThread) &*& [f]std::intrinsics::atomic_points_to(dst, 1, valid) &*& "
           "valid(result) == true;")
BITWISE_UNRESTRICTED = (
    "const unsafe fn atomic_{op}<T: Copy, U: Copy>(dst: *mut T, val: U, order: Ordering) -> T\n"
    "//@ req thread_token(currentThread) &*& "
    "[?f]std::intrinsics::atomic_points_to(dst, 1, (std::intrinsics::atomic_value_allowed)(true));\n"
    "//@ ens thread_token(currentThread) &*& "
    "[f]std::intrinsics::atomic_points_to(dst, 1, (std::intrinsics::atomic_value_allowed)(true));")
VERIFY = "verify"
REFINE = "refine"
CONTROLS = [
    # from_ptr without the documented alignment requirement.
    ("ctor-int-missing-alignment", "macro",
     "ptr as usize % std::mem::align_of::<Self>() == 0 &*&", "true &*&", VERIFY,
     "std::intrinsics::atomic_align_of(int8_t_typeid)) = 0"),
    # A fresh conversion of storage that is not initialized.
    ("ctor-bool-uninitialized", None,
     "if fresh { *ptr |-> ?value } else { [_]frac_borrow('a, atomic_slot(ptr as *u8, std::intrinsics::atomic_bool_byte)) };",
     "if fresh { true } else { [_]frac_borrow('a, atomic_slot(ptr as *u8, std::intrinsics::atomic_bool_byte)) };", VERIFY,
     "No matching heap chunks: points_to<bool>"),
    # Reusing a location without an existing atomic view of it.
    ("ctor-int-reuse-without-slot", "macro",
     "if fresh { *ptr |-> ?value } else { [_]frac_borrow('a, atomic_slot(ptr, (std::intrinsics::atomic_value_allowed)(true))) };",
     "if fresh { *ptr |-> ?value } else { true };", VERIFY,
     "No matching heap chunks: [_]frac_borrow"),
    # An AtomicBool slot that admits any byte would not give back a valid bool.
    ("ctor-bool-unrestricted-byte", "all",
     "std::intrinsics::atomic_bool_byte)", "(std::intrinsics::atomic_value_allowed)(true))",
     VERIFY, "Cannot prove v1 = 0 || v1 = 1"),
    # AtomicPtr needs the alignment of the pointer-sized atomic.
    ("ctor-ptr-missing-alignment-fact", None,
     "        //@ std::intrinsics::atomic_align_of_ptr::<T>();\n", "", VERIFY,
     "std::intrinsics::atomic_align_of(pointer_typeid(T_typeid))) = 0"),
    # A store through a read-only share.
    ("helper-store-read-fraction", None, STORE,
     STORE.replace("(dst, 1, ?valid)", "(dst, ?p, ?valid)").replace("(dst, 1, valid)", "(dst, p, valid)"),
     VERIFY, "No matching heap chunks: [_]std::intrinsics::atomic_points_to<T>(dst, 1, _)"),
    # A generic load through a read-only share (a load may write, for example
    # a 128-bit load implemented with compare-exchange).
    ("helper-load-read-fraction", None, LOAD,
     LOAD.replace("(dst, 1, ?valid)", "(dst, ?p, ?valid)").replace("(dst, 1, valid)", "(dst, p, valid)"),
     VERIFY, "No matching heap chunks: [_]std::intrinsics::atomic_points_to<T>(dst, 1, _)"),
    # Bitwise helpers that admit only unrestricted slots reject the AtomicBool slot.
    ("helper-and-unrestricted-only", None, BITWISE.format(op="and"),
     BITWISE_UNRESTRICTED.format(op="and"), VERIFY,
     "No matching heap chunks: [_]std::intrinsics::atomic_points_to<u8>(ptr, 1, @(@(@std::intrinsics::atomic_value_allowed"),
    # The Boolean slot admits only a Boolean operand.
    ("client-non-boolean-operand", None, "atomic_or(byte, val as u8, order)", "atomic_or(byte, 2, order)",
     VERIFY, "Cannot prove std::intrinsics::atomic_bitwise_allowed"),
    # Through the receiver, the slot is reached only if ptr is its own ref_origin.
    ("client-receiver-without-origin-premise", None,
     "ptr as usize % std::mem::align_of::<AtomicBool>() == 0 &*& ref_origin(ptr) == ptr;",
     "ptr as usize % std::mem::align_of::<AtomicBool>() == 0;", VERIFY,
     "No matching heap chunks: [_]std::intrinsics::atomic_points_to<u8>(ref_origin("),
    # A helper body that differs from the library is caught by the refinement checker.
    ("refinement-changed-ordering", None,
     "Relaxed => intrinsics::atomic_xchg::<T, { AO::Relaxed }>(dst, val),",
     "Relaxed => intrinsics::atomic_xchg::<T, { AO::SeqCst }>(dst, val),", REFINE, "atomic_xchg"),
]


def check_controls():
    module = (HERE / "verified/atomic.rs").read_text() + CLIENT
    macro_start = module.index("macro_rules! atomic_int")
    with tempfile.TemporaryDirectory(prefix="atomic-controls-") as directory:
        work = Path(directory)
        for side in ("original", "verified"):
            shutil.copytree(HERE / side, work / side)
        target = work / "verified/atomic.rs"
        for name, where, old, new, kind, diagnostic in CONTROLS:
            if where == "all":
                mutated = module.replace(old, new)
            elif where == "macro":
                index = module.index(old, macro_start)
                mutated = module[:index] + new + module[index + len(old):]
            else:
                if module.count(old) != 1:
                    sys.exit(f"{name}: expected one occurrence of {old!r}")
                mutated = module.replace(old, new)
            target.write_text(mutated)
            command = verifast(work) if kind == VERIFY else [
                "refinement-checker", "--rustc-args", FLAGS, "original/lib.rs", "verified/lib.rs"]
            status, output = run(command, work)
            if not status or diagnostic not in output:
                sys.exit(f"{name}: expected failure with {diagnostic!r}\n{output[-2000:]}")
            print(f"{name}: rejected as expected")


if __name__ == "__main__":
    check_coverage()
    check_client()
    check_controls()
    print(f"All {len(CONTROLS)} negative controls were rejected.")
