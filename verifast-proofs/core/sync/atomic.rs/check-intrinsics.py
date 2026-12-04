#!/usr/bin/env python3
"""Check that the verifier's toolchain declares the atomic intrinsics as the library does.

VeriFast checks the proof against `core::intrinsics` of the toolchain it runs
with (`rustc --print sysroot`, which needs the `rust-src` component), while the
challenge targets `library/core/src/intrinsics/mod.rs` of this repository. The
contracts in the patched `lib.rsspec` and the translator's ordering decoder
rely on the declarations compared here: `AtomicOrdering` with its
discriminants, and every atomic intrinsic that `atomic.rs` calls. Comments, doc
comments and lint attributes are ignored.
"""

from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[3] / "library/core/src/intrinsics/mod.rs"
INTRINSICS = ["atomic_cxchg", "atomic_cxchgweak", "atomic_load", "atomic_store", "atomic_xchg",
              "atomic_xadd", "atomic_xsub", "atomic_and", "atomic_nand", "atomic_or", "atomic_xor",
              "atomic_max", "atomic_min", "atomic_umin", "atomic_umax"]


# Lint and documentation attributes do not affect the interface.
IGNORED = ("//", "#[allow(", "#[expect(", "#[warn(", "#[deny(", "#[doc")


def code_lines(lines):
    return [line.rstrip() for line in lines if not line.lstrip().startswith(IGNORED) and line.strip()]


def with_attributes(lines, start):
    """The item at `start` and the attribute lines directly above it, skipping comments."""
    first = start
    while first > 0 and (lines[first - 1].lstrip().startswith(("#[", "//"))):
        first -= 1
    return first


def declarations(path):
    lines = path.read_text().splitlines()
    items = {}
    start = next(i for i, line in enumerate(lines) if line.startswith("pub enum AtomicOrdering {"))
    end = lines.index("}", start)
    items["AtomicOrdering"] = code_lines(lines[with_attributes(lines, start):end + 1])
    for name in INTRINSICS:
        found = [i for i, line in enumerate(lines)
                 if re.match(rf"pub const unsafe fn {name}\b", line)]
        if len(found) != 1:
            sys.exit(f"{path}: expected one declaration of {name}, found {len(found)}")
        start = found[0]
        end = start
        while not lines[end].rstrip().endswith(";"):
            end += 1
        items[name] = code_lines(lines[with_attributes(lines, start):end + 1])
    return items


def main():
    sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    toolchain = sysroot / "lib/rustlib/src/rust/library/core/src/intrinsics/mod.rs"
    if not toolchain.exists():
        sys.exit(f"{toolchain} not found: install the rust-src component")
    library, verifier = declarations(LIBRARY), declarations(toolchain)
    differing = [name for name in library if library[name] != verifier[name]]
    for name in differing:
        print(f"{name} in {LIBRARY}:", *library[name], sep="\n  ")
        print(f"{name} in {toolchain}:", *verifier[name], sep="\n  ")
    if differing:
        print("::error title=Atomic intrinsics changed::The library declares "
              f"{', '.join(differing)} differently from the toolchain that checks the "
              "Challenge 7 VeriFast proof. Update the proof's intrinsic contracts and toolchain.")
        sys.exit(1)
    print(f"{len(library)} atomic intrinsic declarations match {toolchain}")


if __name__ == "__main__":
    main()
