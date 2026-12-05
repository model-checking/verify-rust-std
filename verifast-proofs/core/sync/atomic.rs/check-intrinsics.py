#!/usr/bin/env python3
"""Check that the verifier's toolchain declares the atomic intrinsics as the library does.

VeriFast checks the proof against `core::intrinsics` of the toolchain it runs
with (`rustc --print sysroot`, which needs the `rust-src` component), while the
challenge targets `library/core/src/intrinsics/mod.rs` of this repository. The
contracts in the patched `lib.rsspec` and the translator's ordering decoder
rely on the declarations compared here: `AtomicOrdering` with its
discriminants, and every intrinsic used by the verified helpers, each with
its whole outer attribute group, which may span blank lines, comments and
multiline attributes. Comments, whitespace and lint and doc attributes are
ignored. A self-test first checks the scanner on modified copies of a small
synthetic declaration file. The module also calls `atomic_fence` and
`atomic_singlethreadfence`, which are outside Challenge 7 and not compared.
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
IGNORED = ("allow", "expect", "warn", "deny", "doc")


def strip_comments(text):
    """Remove line and block comments, keeping string and character literals."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("//", i):
            i = text.find("\n", i)
            i = n if i < 0 else i
        elif text.startswith("/*", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/*", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("*/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def normalize(text):
    return " ".join(text.split())


def parse_attributes(text, name):
    """Split the text before an item into its outer attributes, failing on anything else."""
    attributes, i, n = [], 0, len(text)
    while True:
        while i < n and text[i].isspace():
            i += 1
        if i == n:
            return attributes
        match = re.compile(r"#\s*\[").match(text, i)
        if not match:
            sys.exit(f"Unexpected text before {name}: {normalize(text[i:])[:80]!r}")
        depth, j, in_string = 1, match.end(), False
        while j < n and depth:
            c = text[j]
            if in_string:
                if c == "\\":
                    j += 1
                elif c == '"':
                    in_string = False
            elif c == '"':
                in_string = True
            elif c == "[":
                depth += 1
            elif c == "]":
                depth -= 1
            j += 1
        if depth:
            sys.exit(f"Unterminated attribute before {name}")
        attribute = normalize(text[match.end():j - 1])
        if not re.match(rf"({'|'.join(IGNORED)})\b", attribute):
            attributes.append(f"#[{attribute}]")
        i = j


def item(lines, start, end, name):
    """The outer attributes and the text of the item on lines start..end.

    The attribute group extends upward, across blank lines, comments and
    multiline attributes, to the end of the previous item.
    """
    first = start
    while first > 0:
        line = strip_comments(lines[first - 1]).strip()
        if line.endswith((";", "}", "{")) or line.startswith("#!["):
            break
        first -= 1
    attributes = parse_attributes(strip_comments("\n".join(lines[first:start])), name)
    return attributes + [normalize(strip_comments("\n".join(lines[start:end + 1])))]


def declarations(text, origin):
    lines = text.splitlines()
    items = {}
    start = next(i for i, line in enumerate(lines) if line.startswith("pub enum AtomicOrdering {"))
    items["AtomicOrdering"] = item(lines, start, lines.index("}", start), "AtomicOrdering")
    for name in INTRINSICS:
        found = [i for i, line in enumerate(lines)
                 if re.match(rf"pub const unsafe fn {name}\b", line)]
        if len(found) != 1:
            sys.exit(f"{origin}: expected one declaration of {name}, found {len(found)}")
        start = end = found[0]
        while not strip_comments(lines[end]).rstrip().endswith(";"):
            end += 1
        items[name] = item(lines, start, end, name)
    return items


def self_test():
    """Regressions for the scanner: changes it must report, and changes it must ignore."""
    text = ("use crate::x;\n\n/// Docs.\n#[derive(Debug)]\npub enum AtomicOrdering {\n"
            "    Relaxed = 0,\n}\n\n" + "".join(
                f"/// Docs.\n#[rustc_intrinsic]\n#[rustc_nounwind]\npub const unsafe fn {name}"
                "<T: Copy, const ORD: AtomicOrdering>(\n    dst: *mut T,\n) -> T;\n\n"
                for name in INTRINSICS))
    load = "#[rustc_intrinsic]\n#[rustc_nounwind]\npub const unsafe fn atomic_load<"
    base = declarations(text, "self-test")
    reported = {
        "attribute after a blank line": '#[cfg(target_arch = "x86_64")]\n\n' + load,
        "attribute between the others": load.replace("]\n#[rustc_nounwind]",
                                                     ']\n\n#[cfg(not(miri))]\n#[rustc_nounwind]'),
        "multiline attribute": '#[cfg(any(\n    target_arch = "x86_64",\n    // a comment\n))]\n' + load,
        "attribute after a comment": '#[cfg(unix)]\n// a comment\n\n' + load,
    }
    ignored = {
        "lint attribute and doc comment": "#[allow(dead_code)]\n/// More docs.\n\n" + load,
        "reformatted signature": load + "T:   Copy,\n    const ORD",
    }
    for label, replacement in {**reported, **ignored}.items():
        if label == "reformatted signature":
            changed_text = text.replace(load + "T: Copy, const ORD", replacement)
        else:
            changed_text = text.replace(load, replacement)
        if changed_text == text:
            sys.exit(f"check-intrinsics.py self-test did not apply: {label}")
        changed = declarations(changed_text, "self-test")["atomic_load"]
        if (changed != base["atomic_load"]) != (label in reported):
            sys.exit(f"check-intrinsics.py self-test failed: {label}")


def main():
    sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    toolchain = sysroot / "lib/rustlib/src/rust/library/core/src/intrinsics/mod.rs"
    if not toolchain.exists():
        sys.exit(f"{toolchain} not found: install the rust-src component")
    self_test()
    library = declarations(LIBRARY.read_text(), LIBRARY)
    verifier = declarations(toolchain.read_text(), toolchain)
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
