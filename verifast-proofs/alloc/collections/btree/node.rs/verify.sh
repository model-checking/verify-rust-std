#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../../.." && pwd)"
cd "$SCRIPT_DIR"

# 1. Verify original/btree/{node,borrow}.rs are byte-identical to library/alloc/src/collections/btree/
for f in node.rs borrow.rs; do
  if ! diff -u "original/btree/$f" "$REPO_ROOT/library/alloc/src/collections/btree/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
  fi
done

# 2. Enforce zero-cheat policy on verified/**/*.rs (no assume, trusted, wrappers, or bodyless lemmas)
#    and count the `leak` commands, which must equal the number documented in TRUSTED-BASE.md
# 2b. Parse every lemma declaration in verified/**/*.rs (each needs a body), compare the type_pred_def /
#    type_proj_def set, and count the calls of the trusted lemmas with a side condition
# 2c. Normal form of verified/, SHA-256 pin of verified/std_extra.rsspec, word counts, line and item pins
python3 - "$SCRIPT_DIR/verified" <<'PY'
import os, re, sys
root = sys.argv[1]
patterns = [
    ("assume(", re.compile(r"\bassume\s*\(")),
    ("#[verifast::trusted]", re.compile(r"#\[verifast::trusted\]")),
    ("assume_correct", re.compile(r"\bassume_correct\b")),
    ("__VeriFast_wrapper", re.compile(r"__VeriFast_wrapper")),
    ("allow_assume", re.compile(r"allow_assume")),
    ("allow_ignore_ref_creation", re.compile(r"allow_ignore_ref_creation")),
    ("bodyless lem", re.compile(r"^\s*(?://@)?\s*(?:lem|lem_auto)\b[^;{]*;\s*$")),
]
# Every occurrence of the word `leak` is counted, comments included, so a `leak` command cannot be missed.
leak_rx = re.compile(r"\bleak\b")
EXPECTED_LEAKS = 7  # TRUSTED-BASE.md section 5, caveat 6
hits = 0
leaks = 0
for dp, _, fns in os.walk(root):
    for fn in sorted(fns):
        if not fn.endswith(".rs"):
            continue
        p = os.path.join(dp, fn)
        for i, line in enumerate(open(p), 1):
            for name, rx in patterns:
                if rx.search(line):
                    print(f"FORBIDDEN [{name}] {p}:{i}: {line.rstrip()}", file=sys.stderr)
                    hits += 1
            leaks += len(leak_rx.findall(line))
if hits != 0:
    sys.exit(1)
print("Zero-cheat static audit on verified/**/*.rs: 0 violations")
print(f"leak commands in verified/**/*.rs: {leaks} (documented: {EXPECTED_LEAKS})")
if leaks != EXPECTED_LEAKS:
    print(f"ERROR: expected {EXPECTED_LEAKS} leak commands, found {leaks}; update TRUSTED-BASE.md and this check together", file=sys.stderr)
    sys.exit(1)
PY

# 2b. Every lemma in verified/**/*.rs has a body, and the type_pred_def/type_proj_def set is the expected one.
(cd "$SCRIPT_DIR" && python3 - <<'PY'
EXPECTED_LEMMAS = 61
EXPECTED_TYPE_DEFS = []
# Trusted lemmas with a side condition that VeriFast does not check (TRUSTED-BASE.md §3, group 5).
EXPECTED_CALLS = {"init_ref_Allocator_at_lifetime_frac": 5, "end_ref_Allocator_at_lifetime_frac": 5}
import glob, re, sys
# Every lemma in the ghost code of verified/**/*.rs must have a body. A lemma without a body is an axiom; axioms
# belong in std_extra.rsspec, where TRUSTED-BASE.md lists them. The declaration is parsed, not pattern-matched:
# name, generics, parameter list, optional result type, then either `;` (no body) or the specification clauses
# followed by `{`.
LEM = re.compile(r"\blem(?:_auto(?:\s*\([^)]*\))?)?\s+([A-Za-z_][A-Za-z0-9_:]*)")
CLAUSE = re.compile(r"(req|ens|decreases|on_unwind_ens)\b")
OPEN, CLOSE = "([{", ")]}"

def ghost_code(src):
    parts = [m.group(1) for m in re.finditer(r"/\*@(.*?)@\*/", src, re.S)]
    parts.append("\n".join(m.group(1) for m in re.finditer(r"(?m)^[ \t]*//@(.*)$", src)))
    text = "\n".join(parts)
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", " ", text)

def skip_ws(t, i):
    while i < len(t) and t[i].isspace():
        i += 1
    return i

def skip_group(t, i, op, cl):
    depth = 0
    while i < len(t):
        c = t[i]
        if c == op:
            depth += 1
        elif c == cl and not (cl == ">" and t[i - 1] == "-"):
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return i

def lemmas_without_body(text):
    found, bad = 0, []
    for m in LEM.finditer(text):
        found += 1
        name, i = m.group(1), skip_ws(text, m.end())
        if text[i:i + 1] == "<":
            i = skip_ws(text, skip_group(text, i, "<", ">"))
        if text[i:i + 1] != "(":
            bad.append((name, "no parameter list"))
            continue
        i = skip_ws(text, skip_group(text, i, "(", ")"))
        if text.startswith("->", i):
            i += 2
            while i < len(text) and text[i] not in ";{" and not re.match(r"\s(?:req|ens|nonghost_callers_only)\b", text[i:i + 24]):
                i += 1
            i = skip_ws(text, i)
        if text[i:i + 1] == ";":
            bad.append((name, "no body"))
            continue
        while True:
            if text.startswith("nonghost_callers_only", i):
                i = skip_ws(text, i + len("nonghost_callers_only"))
                continue
            if not CLAUSE.match(text, i):
                break
            depth = 0
            while i < len(text) and not (text[i] == ";" and depth == 0):
                depth += (text[i] in OPEN) - (text[i] in CLOSE)
                i += 1
            i = skip_ws(text, i + 1)
        if text[i:i + 1] != "{":
            bad.append((name, "no body after the specification"))
    return found, bad

# The check must recognize the forms a bodyless lemma can take; otherwise it proves nothing.
for sample in ("lem f<T>(x: *T);\n req true;\n ens true;\n",
               "lem f(x: i32)\n nonghost_callers_only\n req true;\n ens true;\n lem g() req true; ens true; { }",
               "lem_auto f<'a, T>(x: &'a T) -> bool;\n req true;\n ens result;\n",
               "lem f(x: i32)\n req match o { Option::None => true, Option::Some(v) => v == 1 };\n ens true;\n;"):
    assert [r for _, r in lemmas_without_body(sample)[1]], sample
assert lemmas_without_body("lem f<T>(x: *T) -> bool\n req [1/2](*x |-> ?v);\n ens result == (v == v);\n{ return true; }\nlem g()\n nonghost_callers_only\n req true;\n ens true;\n{}") == (2, [])

# A `type_pred_def` or `type_proj_def` is accepted by VeriFast for any type of this crate without a check
# against rustc, so each one is part of what a reviewer must read. The list below is every such definition in
# verified/**/*.rs; a new one fails this step until it is added here and described in TRUSTED-BASE.md.
total, failed, type_defs = 0, False, []
calls = {name: 0 for name in EXPECTED_CALLS}
for path in sorted(glob.glob("verified/**/*.rs", recursive=True)):
    code = ghost_code(open(path).read())
    found, bad = lemmas_without_body(code)
    total += found
    type_defs += [" ".join(d.split()) for d in re.findall(r"(?m)\btype_(?:pred|proj)_def\b.*;[ \t]*$", code)]
    for name in EXPECTED_CALLS:
        calls[name] += len(re.findall(r"\b" + name + r"(?:::<|\()", code))
    for name, why in bad:
        print(f"ERROR: lemma {name} in {path}: {why}", file=sys.stderr)
        failed = True
if failed:
    sys.exit(1)
if sorted(type_defs) != sorted(EXPECTED_TYPE_DEFS):
    for d in sorted(set(type_defs) - set(EXPECTED_TYPE_DEFS)):
        print(f"ERROR: type definition not in the expected list: {d}", file=sys.stderr)
    for d in sorted(set(EXPECTED_TYPE_DEFS) - set(type_defs)):
        print(f"ERROR: expected type definition not found: {d}", file=sys.stderr)
    print(f"ERROR: found {len(type_defs)} type_pred_def/type_proj_def in verified/**/*.rs, expected {len(EXPECTED_TYPE_DEFS)}", file=sys.stderr)
    sys.exit(1)
if calls != EXPECTED_CALLS:
    for name in EXPECTED_CALLS:
        if calls[name] != EXPECTED_CALLS[name]:
            print(f"ERROR: {calls[name]} calls of the trusted lemma {name} in verified/**/*.rs, expected {EXPECTED_CALLS[name]}", file=sys.stderr)
    sys.exit(1)
if total != EXPECTED_LEMMAS:
    print(f"ERROR: found {total} lemmas in verified/**/*.rs, expected {EXPECTED_LEMMAS}; update this number together with the documents", file=sys.stderr)
    sys.exit(1)
print(f"OK: all {total} lemmas in verified/**/*.rs have a body; {len(type_defs)} type_pred_def/type_proj_def, all in the expected list; calls of side-conditioned trusted lemmas as counted: {calls} (std_extra.rsspec is trusted and not covered).")
PY
)

# 2c. Normal form of verified/ and pins. Steps 2 and 2b read the sources as text. This step rejects every text that
#     VeriFast could read differently from them, pins the trusted files by hash, and counts, over the whole text
#     (comments included), the words that TRUSTED-BASE.md gives numbers for. Every rule fails closed.
(cd "$SCRIPT_DIR" && python3 -I - <<'PY'
PINNED_SHA256 = {
    "verified/std_extra.rsspec":
        "5ad2d2dce2915386ee62faf243aa95c73c085ff1fd8959c420d5b83f9714aa66",
}
OTHER_FILES = {"verified/std_extra.rsspec"}  # the only file under verified/ that is not a .rs file
WORD_COUNTS = {
    "lem": 61,
    "lem_auto": 0,
    "type_pred_def": 0,
    "type_proj_def": 0,
    "allow_dead_code": 80,
    "leak": 7,
    "init_ref_Allocator_at_lifetime_frac": 5,
    "end_ref_Allocator_at_lifetime_frac": 5,
}
# Definitions of the form `pred<..> <Type>.name(..) = ..;` (instances of a type predicate), by name.
# SHA-256 of the sorted lines (leading and trailing spaces removed) that contain each word.
LINE_SHA256 = {
    "type_pred_def": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "type_proj_def": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "allow_dead_code": "251070bf330703046353e3a3e1c34077994614a18d0c096ac0b4531a591ff841",
    "leak": "9271200be607bd6079f3990af31c5d8cc515122c8daf361297cae7e2d0cf3ae0",
    "init_ref_Allocator_at_lifetime_frac": "df4c1d6948152ea77109d02b1a9c574fd6dc891e93beef7cb003f0a3bb368135",
    "end_ref_Allocator_at_lifetime_frac": "504a3c1274bf57ce22a18530257b4167724457abd784071707dc49471fb1e63f",
}
# SHA-256 of the items (see below) in which each trusted lemma with a side condition occurs.
ITEM_SHA256 = {
    "init_ref_Allocator_at_lifetime_frac": "4cb97bc01c794a0648f1ed01ed385717d6004dfc31138a0e3009653b3b080cf2",
    "end_ref_Allocator_at_lifetime_frac": "4cb97bc01c794a0648f1ed01ed385717d6004dfc31138a0e3009653b3b080cf2",
}
TYPE_PRED_INSTANCES = {"own": 2}
FORBIDDEN = [
    (r"(?<!kani::)\bassume\s*\(", "assume(...)"),
    (r"\bassume_correct\b", "assume_correct"),
    (r"__VeriFast_wrapper", "__VeriFast_wrapper"),
    (r"verifast\s*::\s*trusted", "#[verifast::trusted]"),
    (r"allow_assume", "allow_assume"),
    (r"ignore_ref_creation", "ignore_ref_creation"),
    (r"trusted_safe_trait_contract", "trusted_safe_trait_contract"),
    (r"#\s*!?\s*\[\s*path\b", "#[path]"),
    (r"\binclude(?:_str|_bytes)?\s*!", "include!"),
]
import bisect, hashlib, os, re, sys
errors = []

# Files. The trusted files are pinned by hash: a change to one of them is a change of what the proof assumes.
for path, want in sorted(PINNED_SHA256.items()):
    if os.path.islink(path) or not os.path.isfile(path):
        errors.append(f"{path}: not a regular file")
        continue
    got = hashlib.sha256(open(path, "rb").read()).hexdigest()
    if got != want:
        errors.append(f"{path}: sha256 is {got}, pinned is {want}. This file is part of what the proof assumes: "
                      "review the change, update TRUSTED-BASE.md, then update the pin in verify.sh")
sources = []
for dp, dns, fns in os.walk("verified"):
    for n in sorted(dns + fns):
        p = os.path.join(dp, n)
        if os.path.islink(p) or n.startswith("."):
            errors.append(f"{p}: a symbolic link or dot-file under verified/")
        elif n in fns and p.endswith(".rs"):
            sources.append(p)
        elif n in fns and p not in OTHER_FILES:
            errors.append(f"{p}: a file under verified/ that is neither a .rs file nor one of {sorted(OTHER_FILES)}")

# Text. VeriFast reads `//@` to the end of the line and `/*@ ... @*/` as annotations, wherever they start. Steps 2
# and 2b read `//@` only at the start of a line, and end a block at the first `@*/`. The rules below reject every
# text for which the two readings could differ.
texts = {}
for p in sorted(sources):
    try:
        t = open(p, "rb").read().decode("utf-8")
    except UnicodeDecodeError as e:
        errors.append(f"{p}: not UTF-8 ({e})")
        continue
    texts[p] = t
    for m in re.finditer(r"[^\n\x20-\x7e]", t):
        c = m.group(0)
        if c.isspace() or not c.isprintable():
            errors.append(f"{p}:{t.count(chr(10), 0, m.start()) + 1}: character U+{ord(c):04X}; "
                          "the only white space allowed is the space and the line feed")
            break
    for i, line in enumerate(t.split("\n"), 1):
        k = line.find("//@")
        if k >= 0 and line[:k].strip(" ") != "":
            errors.append(f"{p}:{i}: `//@` after other text on the line")
        if k >= 0 and "/*" in line[k:]:
            errors.append(f"{p}:{i}: `/*` in a `//@` line")
    pos = 0
    while True:
        a = t.find("/*@", pos)
        if a < 0:
            break
        b = t.find("@*/", a + 3)
        if b < 0:
            errors.append(f"{p}:{t.count(chr(10), 0, a) + 1}: `/*@` without `@*/`")
            break
        if "/*" in t[a + 3:b] or "*/" in t[a + 3:b]:
            errors.append(f"{p}:{t.count(chr(10), 0, a) + 1}: a comment delimiter inside this `/*@ ... @*/` block")
        pos = b + 3
    if t.count("/*@") != t.count("@*/"):
        errors.append(f"{p}: {t.count('/*@')} `/*@` but {t.count('@*/')} `@*/`")
    for rx, what in FORBIDDEN:
        for m in re.finditer(rx, t):
            errors.append(f"{p}:{t.count(chr(10), 0, m.start()) + 1}: forbidden: {what}")

# Counts over the whole text of verified/**/*.rs, comments and strings included, so that no spelling or position
# of a word escapes them. A change of a count must be made here and in the documents together.
whole = "\n".join(texts[p] for p in sorted(texts))
counts = {}
for word, want in WORD_COUNTS.items():
    counts[word] = len(re.findall(r"(?<![A-Za-z0-9_])" + re.escape(word) + r"(?![A-Za-z0-9_])", whole))
    if counts[word] != want:
        errors.append(f"the word `{word}` occurs {counts[word]} times in verified/**/*.rs, expected {want}")

# Lines. The counts do not see a change inside a line, such as other arguments for a call of a trusted lemma
# with a side condition or one more chunk in a `leak` command. Every line that contains one of these words is
# pinned: the SHA-256 of the sorted lines is fixed here, so such a change is also a change of this script.
for word, want in LINE_SHA256.items():
    rx = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(word) + r"(?![A-Za-z0-9_])")
    lines = sorted(l.strip(" ") for l in whole.split("\n") if rx.search(l))
    got = hashlib.sha256("\n".join(lines).encode()).hexdigest()
    if got != want:
        errors.append(f"the lines that contain `{word}` changed (sha256 {got}, pinned {want}); they are now:\n    "
                      + "\n    ".join(lines))

# Items. A line pin does not see a call that moves to another function, nor a change on a line next to the call that
# the side condition depends on. For each trusted lemma with a side condition (ITEM_SHA256), the whole text of every
# item in which its name occurs is pinned as well: from the header line of the `fn`, `lem`, `lem_auto`, `fix`, `pred`
# or `pred_ctor` at or before the occurrence to the next such header line, with the file name.
ITEM_HEADER = re.compile(r"(?m)^[ ]*(?://@[ ]*)?(?:pub(?:\([^)\n]*\))?[ ]+)?(?:const[ ]+)?(?:unsafe[ ]+)?"
                         r"(?:fn|lem|lem_auto|fix|pred|pred_ctor)[ ]+[A-Za-z_]")
def item_texts(texts, word):
    rx = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(word) + r"(?![A-Za-z0-9_])")
    out = []
    for p in sorted(texts):
        t = texts[p]
        starts = [m.start() for m in ITEM_HEADER.finditer(t)]
        seen = set()
        for m in rx.finditer(t):
            i = bisect.bisect_right(starts, m.start()) - 1
            a = starts[i] if i >= 0 else 0
            b = starts[i + 1] if i + 1 < len(starts) else len(t)
            if (a, b) not in seen:
                seen.add((a, b))
                out.append(p + "\n" + t[a:b])
    return out
for word, want in ITEM_SHA256.items():
    items = item_texts(texts, word)
    got = hashlib.sha256("\n\x00\n".join(items).encode()).hexdigest()
    if got != want:
        errors.append(f"the items that contain `{word}` changed (sha256 {got}, pinned {want}); they start with:\n    "
                      + "\n    ".join(i.split("\n")[0] + ": " + i.split("\n")[1].strip(" ") for i in items))

# Instances of type predicates. `pred<..> <Type>.own(..)` and `.share(..)` come with proof obligations; an instance
# of another type predicate (one declared in std_extra.rsspec) is a definition that VeriFast takes as given, like a
# `type_pred_def`. The number of instances per predicate name is fixed here.
import collections
inst = dict(collections.Counter(
    m.group(1) for m in re.finditer(r"(?<![A-Za-z0-9_])pred\s*<[^;={}]*?\.\s*([A-Za-z0-9_]+)\s*\(", whole)))
if inst != TYPE_PRED_INSTANCES:
    errors.append(f"type predicate instances `pred<..> <Type>.name(..)` by name: {inst}, expected {TYPE_PRED_INSTANCES}")

if errors:
    for e in errors:
        print("ERROR: " + e, file=sys.stderr)
    sys.exit(1)
print(f"OK: verified/ is in normal form ({len(texts)} .rs files); pinned: {sorted(PINNED_SHA256)}; word counts: {counts}; lines pinned for {len(LINE_SHA256)} words; items pinned for {len(ITEM_SHA256)} words; type predicate instances: {inst}")
PY
)

# 3. Reproducibly build/cache patched VeriFast 26.10
VF_OUT_DIR="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch4}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_OUT_DIR"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
RUST_TOOLCHAIN_LIB="$("$RUSTC" --print sysroot)/lib"
VF_BIN="$VF_OUT_DIR/bin"

export LD_LIBRARY_PATH="$VF_BIN:$RUST_TOOLCHAIN_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

TMP_OUT="$(mktemp -d)"
trap 'rm -rf "$TMP_OUT"' EXIT

# All 34 explicit Challenge 4 targets (26 core + 8 unbounded loop/recursion) + core backing functions
REQUIRED_FNS=(
  # 26 explicit core targets
  "btree::node::LeafNode::<K, V>::new"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>::as_internal_mut"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::len"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::ascend"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::first_edge"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::last_edge"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::first_kv"
  "btree::node::NodeRef::<BorrowType, K, V, Type>::last_kv"
  "btree::node::NodeRef::<btree::node::marker::Immut<'a>, K, V, Type>::into_leaf"
  "btree::node::NodeRef::<btree::node::marker::Immut<'a>, K, V, Type>::keys"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, Type>::as_leaf_mut"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, Type>::into_leaf_mut"
  "btree::node::NodeRef::<btree::node::marker::Dying, K, V, Type>::as_leaf_dying"
  "btree::node::NodeRef::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>::pop_internal_level"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>::push"
  # `NodeRef::push` exists for leaf and for internal nodes; both are required.
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>::push"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::KV>::left_edge"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::KV>::right_edge"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::Edge>::left_kv"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, NodeType>, btree::node::marker::Edge>::right_kv"
  "btree::node::Handle::<btree::node::NodeRef<BorrowType, K, V, btree::node::marker::Internal>, btree::node::marker::Edge>::descend"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Immut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_kv"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::key_mut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_val_mut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_kv_mut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::ValMut<'a>, K, V, NodeType>, btree::node::marker::KV>::into_kv_valmut"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, NodeType>, btree::node::marker::KV>::kv_mut"
  # 8 explicit unbounded loop/recursion targets
  "btree::node::NodeRef::<btree::node::marker::Owned, K, V, btree::node::marker::Internal>::new_internal"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::Edge>::insert_recursing"
  "btree::node::BalancingContext::<'a, K, V>::do_merge"
  "btree::node::BalancingContext::<'a, K, V>::merge_tracking_child_edge"
  "btree::node::BalancingContext::<'a, K, V>::steal_left"
  "btree::node::BalancingContext::<'a, K, V>::steal_right"
  "btree::node::BalancingContext::<'a, K, V>::bulk_steal_left"
  "btree::node::BalancingContext::<'a, K, V>::bulk_steal_right"
  # Key structural and mutation backing functions
  "btree::node::InternalNode::<K, V>::new"
  "btree::node::NodeRef::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>::push_internal_level"
  "btree::node::NodeRef::<btree::node::marker::Dying, K, V, btree::node::marker::LeafOrInternal>::deallocate_and_ascend"
  "btree::node::NodeRef::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>::correct_all_childrens_parent_links"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::Edge>::insert"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>, btree::node::marker::Edge>::insert"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::KV>::split"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>, btree::node::marker::KV>::split"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Leaf>, btree::node::marker::KV>::remove"
  "btree::node::Handle::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>, btree::node::marker::Edge>::move_suffix"
  "btree::node::BalancingContext::<'a, K, V>::do_merge_nodes"
  "btree::node::BalancingContext::<'a, K, V>::merge_tracking_parent"
  "btree::node::BalancingContext::<'a, K, V>::merge_tracking_child"
  "btree::node::slice_insert"
  "btree::node::slice_remove"
  "btree::node::slice_shl"
  "btree::node::slice_shr"
  "btree::node::move_to_slice"
  "btree::node::splitpoint"
  # Sibling btree/borrow.rs unsafe functions (3/3)
  "btree::borrow::DormantMutRef::<'a, T>::awaken"
  "btree::borrow::DormantMutRef::<'a, T>::reborrow"
  "btree::borrow::DormantMutRef::<'a, T>::reborrow_shared"
)

# 4 & 5. Dual-mode VeriFast verification + completeness check + refinement-checker
for MODE in on off; do
  echo "=== Verifying alloc::collections::btree::node (debug-assertions=$MODE) ==="
  RUSTC_ARGS="--edition=2024 --crate-type=lib --crate-name=vrs_btree_node --out-dir $TMP_OUT -C debug-assertions=$MODE -A warnings"
  VF_LOG="$TMP_OUT/vf-$MODE.log"

  "$VF_BIN/verifast" -verbose 1 -ignore_unwind_paths -skip_specless_fns \
    -extern_spec "std=$SCRIPT_DIR/verified/std_extra.rsspec" \
    -rustc_args "$RUSTC_ARGS" verified/lib.rs > "$VF_LOG" 2>&1 || {
      # The message first (VeriFast prints the source lines of the failing function after it), then the end of the log.
      grep -n -m 5 "rror" "$VF_LOG" | cut -c1-1000 >&2 || true
      tail -n 60 "$VF_LOG" >&2
      exit 1
    }
  grep "0 errors found" "$VF_LOG"

  # The functions of verified/ that VeriFast verified must be exactly those listed in verified-functions.txt (the
  # names printed by `-verbose 1`, sorted; a name printed n times is listed n times). Under -skip_specless_fns a function that
  # loses its contract is skipped without an error; this comparison reports it. After a deliberate change of the
  # set of verified functions, regenerate the file with VF_UPDATE_FUNCTION_LIST=1 (written in the
  # debug-assertions=on run; the debug-assertions=off run is then compared with it). Such a run does not check the
  # list, so it ends with exit status 3.
  python3 - "$VF_LOG" "$SCRIPT_DIR/verified-functions.txt" "${VF_UPDATE_FUNCTION_LIST:-0}" "$MODE" <<'PY'
import collections, re, sys
log, lst, update, mode = sys.argv[1:5]
# A log line is "<seconds>s: <file>(<position>): Verifying function '<name>'". Functions of VeriFast's own
# library files (an absolute path) are left out; those of this proof have a path under verified/.
names = []
for line in open(log, errors="replace"):
    if "Verifying function '" in line:
        m = re.match(r"^\s*[0-9.]+s: (.+?)\([0-9][^()]*\): Verifying function '(.*)'\s*$", line)
        if not m:
            sys.exit(f"ERROR: unexpected line in the VeriFast log: {line!r}")
        if m.group(1).startswith("verified/"):
            names.append(m.group(2))
        elif not m.group(1).startswith("/"):
            sys.exit(f"ERROR: the VeriFast log names a function of a file that is neither under verified/ nor a VeriFast library file: {line!r}")
if not names:
    sys.exit("ERROR: the VeriFast log names no verified function under verified/")
if update == "1" and mode == "on":
    open(lst, "w").write("".join(n + "\n" for n in sorted(names)))
    print(f"Wrote {len(names)} function names to verified-functions.txt")
    sys.exit(0)
want = [l.rstrip("\n") for l in open(lst) if l.strip()]
got, exp = collections.Counter(names), collections.Counter(want)
if got != exp:
    for n in sorted((exp - got).elements()):
        print(f"ERROR: listed in verified-functions.txt but not verified (debug-assertions={mode}): {n}", file=sys.stderr)
    for n in sorted((got - exp).elements()):
        print(f"ERROR: verified but not listed in verified-functions.txt (debug-assertions={mode}): {n}", file=sys.stderr)
    sys.exit(1)
print(f"OK: VeriFast verified exactly the {len(names)} functions listed in verified-functions.txt (debug-assertions={mode}).")
PY

  # Check every target function was verified (not silently skipped)
  for fn in "${REQUIRED_FNS[@]}"; do
    if ! grep -Fq "Verifying function '$fn'" "$VF_LOG"; then
      echo "ERROR: Expected verified function missing from log (debug-assertions=$MODE): $fn" >&2
      exit 1
    fi
  done
  echo "Completeness check PASSED: all ${#REQUIRED_FNS[@]} required functions (including 34/34 explicit Challenge 4 targets) verified (debug-assertions=$MODE)"

  "$VF_BIN/refinement-checker" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

if [ "${VF_UPDATE_FUNCTION_LIST:-0}" = "1" ]; then
  echo "verified-functions.txt was regenerated by this run, so this run did not check it. Run verify.sh again without VF_UPDATE_FUNCTION_LIST." >&2
  exit 3
fi

echo "Challenge 4 (alloc::collections::btree::node): ALL 34/34 explicit targets (110/119 original functions + 9 verified-only helpers) verified and refinement-checked (debug-assertions=on and off)."
