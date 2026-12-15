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
EXPECTED_CALLS = {}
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
  # debug-assertions=on run; the debug-assertions=off run is then compared with it).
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

echo "Challenge 4 (alloc::collections::btree::node): ALL 34/34 explicit targets (110/119 original functions + 9 verified-only helpers) verified and refinement-checked (debug-assertions=on and off)."
