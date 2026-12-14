//! Zero-dependency verification helper for Challenge 7 MIR, inventory, and interface checks.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

const PREFIX: &str = "sync::atomic::";

fn fail(msg: impl AsRef<str>) -> ! {
    eprintln!("ERROR: {}", msg.as_ref());
    process::exit(1);
}

fn require(cond: bool, msg: impl AsRef<str>) {
    if !cond {
        fail(msg);
    }
}

fn read_text(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| fail(format!("read {}: {e}", path.display())))
}

fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn is_local(s: &str) -> bool {
    s.strip_prefix('_').is_some_and(is_digits)
}

fn is_bb(s: &str) -> bool {
    s.strip_prefix("bb").is_some_and(is_digits)
}

fn is_ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn strip_move_or_copy(s: &str) -> Option<&str> {
    s.strip_prefix("copy ").or_else(|| s.strip_prefix("move "))
}

fn mir_blocks(path: &Path) -> BTreeMap<String, Vec<String>> {
    let text = read_text(path);
    let mut blocks = BTreeMap::new();
    let mut current: Option<String> = None;
    let mut lines: Vec<String> = Vec::new();
    for raw in text.lines() {
        if current.is_none() {
            if let Some(rest) = raw.strip_prefix("    bb") {
                if let Some(end) = rest.find(|c: char| !c.is_ascii_digit()) {
                    let digits = &rest[..end];
                    let tail = &rest[end..];
                    if !digits.is_empty() && (tail == ": {" || tail == " (cleanup): {") {
                        current = Some(format!("bb{digits}"));
                        lines.clear();
                    }
                }
            }
        } else if raw == "    }" {
            let name = current.take().unwrap();
            blocks.insert(name, std::mem::take(&mut lines));
        } else {
            let code = raw.split("//").next().unwrap_or("").trim();
            if code.is_empty() {
                continue;
            }
            if let Some(inner) = code
                .strip_prefix("StorageLive(")
                .or_else(|| code.strip_prefix("StorageDead("))
                .and_then(|s| s.strip_suffix(");"))
            {
                if is_local(inner) {
                    continue;
                }
            }
            lines.push(code.to_string());
        }
    }
    require(
        current.is_none(),
        format!("unclosed MIR block in {}", path.display()),
    );
    blocks
}

fn parse_tsv(path: &Path) -> Vec<HashMap<String, String>> {
    let text = read_text(path);
    let mut iter = text.lines().filter(|l| !l.is_empty());
    let header: Vec<&str> = iter
        .next()
        .unwrap_or_else(|| fail(format!("empty TSV {}", path.display())))
        .split('\t')
        .collect();
    let mut out = Vec::new();
    for line in iter {
        let fields: Vec<&str> = line.split('\t').collect();
        require(
            fields.len() == header.len(),
            format!("malformed TSV row in {}: {line}", path.display()),
        );
        let mut row = HashMap::new();
        for (k, v) in header.iter().zip(fields.iter()) {
            row.insert((*k).to_string(), (*v).to_string());
        }
        out.push(row);
    }
    out
}

fn parse_owners(path: &Path) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for line in read_text(path).lines().filter(|l| !l.is_empty()) {
        let (k, v) = line
            .split_once('\t')
            .unwrap_or_else(|| fail(format!("bad owners row: {line}")));
        map.insert(k.to_string(), v.to_string());
    }
    map
}

fn parse_edges_with_outgoing(
    report: &str,
) -> (
    HashMap<(String, String), Vec<String>>,
    HashMap<String, Vec<String>>,
) {
    let mut calls: HashMap<(String, String), Vec<String>> = HashMap::new();
    let mut outgoing: HashMap<String, Vec<String>> = HashMap::new();
    let mut sites: HashSet<(String, String)> = HashSet::new();
    for line in report.lines() {
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.first().copied() == Some("edge") {
            require(
                cols.len() == 5 && is_bb(cols[4]),
                format!("missing MIR callsite: {line}"),
            );
            let site = (cols[1].to_string(), cols[4].to_string());
            require(
                sites.insert(site.clone()),
                format!("duplicate receipt for {:?}", site),
            );
            calls
                .entry((cols[1].to_string(), cols[2].to_string()))
                .or_default()
                .push(cols[3].to_string());
            outgoing
                .entry(cols[1].to_string())
                .or_default()
                .push(cols[2].to_string());
        }
    }
    (calls, outgoing)
}

fn parse_edges(report: &str) -> HashMap<(String, String), Vec<String>> {
    parse_edges_with_outgoing(report).0
}

fn extract_atomic_orderings(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let needle = "AtomicOrdering::";
    let mut rest = s;
    while let Some(idx) = rest.find(needle) {
        let after = &rest[idx + needle.len()..];
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(after.len());
        if end > 0 {
            out.push(after[..end].to_string());
        }
        rest = &after[end..];
    }
    out
}

fn order_discriminant(name: &str) -> &'static str {
    match name {
        "Relaxed" => "0",
        "Release" => "1",
        "Acquire" => "2",
        "AcqRel" => "3",
        "SeqCst" => "4",
        other => fail(format!("unknown Ordering {other}")),
    }
}

fn parse_switch_targets(inner: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for edge in inner.split(", ") {
        let (k, v) = edge
            .split_once(": ")
            .unwrap_or_else(|| fail(format!("bad switch edge: {edge}")));
        require(is_bb(v), format!("bad switch target: {edge}"));
        out.push((k.to_string(), v.to_string()));
    }
    out
}

fn parse_goto_or_false_edge(line: &str) -> Option<&str> {
    if let Some(bb) = line
        .strip_prefix("goto -> ")
        .and_then(|s| s.strip_suffix(';'))
    {
        if is_bb(bb) {
            return Some(bb);
        }
    }
    if let Some(rest) = line
        .strip_prefix("falseEdge -> [real: ")
        .and_then(|s| s.strip_suffix("];"))
    {
        if let Some((real, imag)) = rest.split_once(", imaginary: ") {
            if is_bb(real) && is_bb(imag) {
                return Some(real);
            }
        }
    }
    None
}

fn is_supported_tail_stmt(line: &str) -> bool {
    if let Some(inner) = line
        .strip_prefix("PlaceMention(")
        .and_then(|s| s.strip_suffix(");"))
    {
        return is_local(inner);
    }
    let Some((lhs, rhs)) = line.strip_suffix(';').and_then(|s| s.split_once(" = ")) else {
        return false;
    };
    if !is_local(lhs) {
        return false;
    }
    if rhs == "const ()" {
        return true;
    }
    if let Some(src) = strip_move_or_copy(rhs) {
        if is_local(src) {
            return true;
        }
        if let Some(inner) = src.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            for suffix in [".0: T", ".1: T", ".0: bool", ".1: bool"] {
                if let Some(loc) = inner.strip_suffix(suffix) {
                    if is_local(loc) {
                        return true;
                    }
                }
            }
        }
    }
    for prefix in [
        "result::Result::<T, T>::Ok(move ",
        "result::Result::<T, T>::Err(move ",
    ] {
        if let Some(loc) = rhs.strip_prefix(prefix).and_then(|s| s.strip_suffix(')')) {
            if is_local(loc) {
                return true;
            }
        }
    }
    false
}

fn parse_atomic_call_name(line: &str) -> Option<String> {
    let (_, rhs) = line.split_once(" = ")?;
    let rhs = rhs.strip_prefix("intrinsics::").unwrap_or(rhs);
    let (name, _) = rhs.split_once("::<")?;
    if name.starts_with("atomic_") && is_ident(name) {
        Some(name.to_string())
    } else {
        None
    }
}

fn check_route_tail(
    blocks: &BTreeMap<String, Vec<String>>,
    start: &str,
    terminal: &str,
    first_call: &str,
) {
    fn visit(
        blocks: &BTreeMap<String, Vec<String>>,
        block: &str,
        terminal: &str,
        first_call: &str,
        active: &mut HashSet<String>,
        finished: &mut HashSet<String>,
    ) {
        if finished.contains(block) {
            return;
        }
        require(
            !active.contains(block),
            format!("{first_call}: loop after the call at {block}"),
        );
        active.insert(block.to_string());
        let stmts = blocks
            .get(block)
            .unwrap_or_else(|| fail(format!("{first_call}: missing block {block}")));
        let (end, body) = stmts
            .split_last()
            .unwrap_or_else(|| fail(format!("{first_call}: empty block {block}")));
        for line in body {
            require(
                is_supported_tail_stmt(line),
                format!("{first_call}/{block}: unsupported tail statement {line}"),
            );
        }
        if end == terminal {
            // Done
        } else if let Some(next) = parse_goto_or_false_edge(end) {
            visit(blocks, next, terminal, first_call, active, finished);
        } else if let Some(inner) = end
            .strip_prefix("switchInt(")
            .and_then(|s| s.strip_suffix("];"))
            .and_then(|s| s.split_once(") -> ["))
        {
            require(
                strip_move_or_copy(inner.0).is_some_and(is_local),
                format!("{first_call}/{block}: bad switchInt {end}"),
            );
            for (_, tgt) in parse_switch_targets(inner.1) {
                visit(blocks, &tgt, terminal, first_call, active, finished);
            }
        } else if let Some(callee) = parse_atomic_call_name(end) {
            fail(format!(
                "{first_call}: second atomic call {callee} at {block}"
            ));
        } else {
            fail(format!(
                "{first_call}/{block}: expected path to {terminal}, found {end}"
            ));
        }
        active.remove(block);
        finished.insert(block.to_string());
    }

    let mut active = HashSet::new();
    let mut finished = HashSet::new();
    visit(
        blocks,
        start,
        terminal,
        first_call,
        &mut active,
        &mut finished,
    );
}

#[derive(Clone)]
enum OrdVal {
    Scalar(String),
    Pair(String, String),
    Unknown,
}

fn ordering_route(
    blocks: &BTreeMap<String, Vec<String>>,
    inputs: &[String],
    helper: &str,
    intrinsic: &str,
    order: &str,
) {
    let parts: Vec<&str> = order.split('/').collect();
    require(
        inputs.len() == parts.len(),
        format!(
            "{helper}: expected {} ordering inputs, found {}",
            parts.len(),
            inputs.len()
        ),
    );
    let mut values: HashMap<String, OrdVal> = HashMap::new();
    for (inp, ord) in inputs.iter().zip(parts.iter()) {
        values.insert(
            inp.clone(),
            OrdVal::Scalar(order_discriminant(ord).to_string()),
        );
    }
    let mut block = "bb0".to_string();
    let mut seen = HashSet::new();
    while seen.insert(block.clone()) {
        let stmts = blocks
            .get(&block)
            .unwrap_or_else(|| fail(format!("{helper}: missing block {block}")));
        let mut advanced = false;
        for line in stmts {
            if let Some(inner) = line
                .strip_prefix("PlaceMention(")
                .and_then(|s| s.strip_suffix(");"))
            {
                if is_local(inner) {
                    continue;
                }
            }
            if let Some(next) = parse_goto_or_false_edge(line) {
                block = next.to_string();
                advanced = true;
                break;
            }
            if let Some(rest) = line
                .strip_prefix("switchInt(move ")
                .and_then(|s| s.strip_suffix("];"))
            {
                if let Some((loc, branches)) = rest.split_once(") -> [") {
                    if is_local(loc) {
                        let targets = parse_switch_targets(branches);
                        let disc = match values.get(loc) {
                            Some(OrdVal::Scalar(s)) => s.as_str(),
                            _ => fail(format!("{helper}/{block}: non-scalar switch local {loc}")),
                        };
                        let next = targets
                            .iter()
                            .find(|(k, _)| k == disc)
                            .or_else(|| targets.iter().find(|(k, _)| k == "otherwise"))
                            .map(|(_, v)| v.clone())
                            .unwrap_or_else(|| {
                                fail(format!(
                                    "{helper}/{block}: missing switch target for {disc}"
                                ))
                            });
                        block = next;
                        advanced = true;
                        break;
                    }
                }
            }
            if let Some((lhs, rhs)) = line.strip_suffix(';').and_then(|s| s.split_once(" = ")) {
                if is_local(lhs) {
                    if let Some(src) = strip_move_or_copy(rhs).filter(|s| is_local(s)) {
                        let v = values.get(src).cloned().unwrap_or(OrdVal::Unknown);
                        values.insert(lhs.to_string(), v);
                        continue;
                    }
                    if let Some(inner) =
                        rhs.strip_prefix("(move ").and_then(|s| s.strip_suffix(')'))
                    {
                        if let Some((a, b)) = inner.split_once(", move ") {
                            if is_local(a) && is_local(b) {
                                let va = match values.get(a) {
                                    Some(OrdVal::Scalar(s)) => s.clone(),
                                    _ => fail(format!("{helper}/{block}: bad pair element {a}")),
                                };
                                let vb = match values.get(b) {
                                    Some(OrdVal::Scalar(s)) => s.clone(),
                                    _ => fail(format!("{helper}/{block}: bad pair element {b}")),
                                };
                                values.insert(lhs.to_string(), OrdVal::Pair(va, vb));
                                continue;
                            }
                        }
                    }
                    if let Some(inner) = rhs
                        .strip_prefix("discriminant(")
                        .and_then(|s| s.strip_suffix(')'))
                    {
                        if is_local(inner) {
                            let v = values.get(inner).cloned().unwrap_or(OrdVal::Unknown);
                            values.insert(lhs.to_string(), v);
                            continue;
                        }
                        if let Some(tup) = inner
                            .strip_prefix('(')
                            .and_then(|s| s.strip_suffix(": sync::atomic::Ordering)"))
                        {
                            if let Some((base, idx)) = tup.rsplit_once('.') {
                                if is_local(base) && (idx == "0" || idx == "1") {
                                    let val = match values.get(base) {
                                        Some(OrdVal::Pair(a, b)) => {
                                            if idx == "0" {
                                                OrdVal::Scalar(a.clone())
                                            } else {
                                                OrdVal::Scalar(b.clone())
                                            }
                                        }
                                        _ => fail(format!(
                                            "{helper}/{block}: non-pair discriminant {inner}"
                                        )),
                                    };
                                    values.insert(lhs.to_string(), val);
                                    continue;
                                }
                            }
                        }
                    }
                    if let Some((call_part, term_part)) = rhs.split_once(") -> [return: ") {
                        if let Some((ret_bb, unw_bb)) = term_part
                            .strip_suffix(']')
                            .and_then(|s| s.split_once(", unwind: "))
                        {
                            if is_bb(ret_bb) && is_bb(unw_bb) {
                                let no_pref =
                                    call_part.strip_prefix("intrinsics::").unwrap_or(call_part);
                                if let Some((callee, after_lt)) = no_pref.split_once("::<") {
                                    if callee.starts_with("atomic_") && is_ident(callee) {
                                        if let Some((generics, _)) = after_lt.split_once(">(") {
                                            let actual =
                                                extract_atomic_orderings(generics).join("/");
                                            require(
                                                callee == intrinsic && actual == order,
                                                format!(
                                                    "{helper} input {order} reached {callee}/{actual} at {block}"
                                                ),
                                            );
                                            let first_call = format!(
                                                "{helper} input {order} called {intrinsic} at {block}"
                                            );
                                            check_route_tail(
                                                blocks,
                                                unw_bb,
                                                "resume;",
                                                &first_call,
                                            );
                                            check_route_tail(
                                                blocks,
                                                ret_bb,
                                                "return;",
                                                &first_call,
                                            );
                                            return;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            fail(format!(
                "{helper}/{block}: unsupported ordering path {line}"
            ));
        }
        require(advanced, format!("{helper}/{block}: missing terminator"));
    }
    fail(format!("{helper}: loop in ordering dispatch"));
}

fn extract_ordering_inputs(path: &Path) -> Vec<String> {
    let text = read_text(path);
    let sig = text
        .lines()
        .find(|l| l.starts_with("fn "))
        .unwrap_or_else(|| fail(format!("missing fn signature in {}", path.display())));
    let mut out = Vec::new();
    let needle = ": atomic::Ordering";
    let mut start = 0;
    while let Some(pos) = sig[start..].find(needle) {
        let abs = start + pos;
        let after = &sig[abs + needle.len()..];
        let boundary = after
            .chars()
            .next()
            .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_');
        if boundary {
            let before = &sig[..abs];
            let loc_start = before
                .rfind(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .map_or(0, |i| i + 1);
            let loc = &before[loc_start..];
            if is_local(loc) {
                out.push(loc.to_string());
            }
        }
        start = abs + needle.len();
    }
    out
}

fn check_routes(mir_dir: &Path, cases: &[HashMap<String, String>]) {
    let mut cache: HashMap<String, (BTreeMap<String, Vec<String>>, Vec<String>)> = HashMap::new();
    for case in cases {
        let helper = &case["unsafe_helper"];
        let entry = cache.entry(helper.clone()).or_insert_with(|| {
            let file = mir_dir.join(format!("core.sync-atomic-{helper}.built.after.mir"));
            let inputs = extract_ordering_inputs(&file);
            (mir_blocks(&file), inputs)
        });
        ordering_route(
            &entry.0,
            &entry.1,
            helper,
            &case["compiler_intrinsic"],
            &case["ordering"],
        );
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum BoolVal {
    Str(&'static str),
    Byte(&'static str),
    Helper(String, u8),
    U8(u8),
    Bool(bool),
    Public(String, bool),
}

fn trace_bool_cas(blocks: &BTreeMap<String, Vec<String>>, method: &str, outcome: &str, old: u8) {
    let mut values: HashMap<String, BoolVal> = HashMap::from([
        ("_1".into(), BoolVal::Str("receiver")),
        ("_2".into(), BoolVal::Str("expected")),
        ("_3".into(), BoolVal::Str("replacement")),
        ("_4".into(), BoolVal::Str("success")),
        ("_5".into(), BoolVal::Str("failure")),
    ]);
    let mut block = "bb0".to_string();
    let mut visited = HashSet::new();
    let mut calls: Vec<String> = Vec::new();
    while visited.insert(block.clone()) {
        let stmts = blocks
            .get(&block)
            .unwrap_or_else(|| fail(format!("{method}: missing block {block}")));
        let mut next_block: Option<String> = None;
        for (index, line) in stmts.iter().enumerate() {
            let last = index + 1 == stmts.len();
            if let Some((dst, rhs)) = line.strip_suffix(';').and_then(|s| s.split_once(" = ")) {
                if is_local(dst) {
                    if rhs == "const sync::atomic::EMULATE_ATOMIC_BOOL" {
                        values.insert(dst.into(), BoolVal::U8(0));
                    } else if rhs == "const ()" {
                        values.insert(dst.into(), BoolVal::Str("unit"));
                    } else if rhs
                        == "&((*_1).0: cell::UnsafeCell<sync::atomic::private::Align1<u8>>)"
                    {
                        values.insert(dst.into(), BoolVal::Str("receiver-cell"));
                    } else if let Some(src) = rhs.strip_prefix("copy ").filter(|s| is_local(s)) {
                        let v = values
                            .get(src)
                            .cloned()
                            .unwrap_or_else(|| fail(format!("{method}: missing {src}")));
                        values.insert(dst.into(), v);
                    } else if let Some(src) = rhs
                        .strip_prefix("move ")
                        .and_then(|s| s.strip_suffix(" as u8 (IntToInt)"))
                        .filter(|s| is_local(s))
                    {
                        let v = values
                            .get(src)
                            .unwrap_or_else(|| fail(format!("{method}: missing {src}")));
                        match v {
                            BoolVal::Str("expected") => {
                                values.insert(dst.into(), BoolVal::Byte("expected"))
                            }
                            BoolVal::Str("replacement") => {
                                values.insert(dst.into(), BoolVal::Byte("replacement"))
                            }
                            _ => fail("cast did not consume an original bool operand"),
                        };
                    } else if let Some(src) = rhs
                        .strip_prefix("discriminant(")
                        .and_then(|s| s.strip_suffix(')'))
                        .filter(|s| is_local(s))
                    {
                        require(
                            values.get(src) == Some(&BoolVal::Helper(outcome.into(), old)),
                            "discriminator did not come from the helper",
                        );
                        values.insert(dst.into(), BoolVal::U8(if outcome == "Ok" { 0 } else { 1 }));
                    } else if let Some(inner) = rhs
                        .strip_prefix("copy ((")
                        .and_then(|s| s.strip_suffix(").0: u8)"))
                    {
                        let (loc, tag) = inner.split_once(" as ").unwrap_or_else(|| {
                            fail(format!("{method}/{block}: bad projection {line}"))
                        });
                        require(
                            is_local(loc)
                                && (tag == "Ok" || tag == "Err")
                                && outcome == tag
                                && values.get(loc) == Some(&BoolVal::Helper(tag.into(), old)),
                            "wrong byte result projection",
                        );
                        values.insert(dst.into(), BoolVal::U8(old));
                    } else if let Some(src) = rhs
                        .strip_prefix("Ne(move ")
                        .and_then(|s| s.strip_suffix(", const 0_u8)"))
                        .filter(|s| is_local(s))
                    {
                        require(
                            values.get(src) == Some(&BoolVal::U8(old)),
                            "boolean return does not use the observed byte",
                        );
                        values.insert(dst.into(), BoolVal::Bool(old != 0));
                    } else if let Some(rest) = rhs.strip_prefix("result::Result::<bool, bool>::") {
                        let (tag, loc) = rest
                            .split_once("(move ")
                            .and_then(|(t, r)| r.strip_suffix(')').map(|l| (t, l)))
                            .unwrap_or_else(|| {
                                fail(format!("{method}/{block}: bad Result {line}"))
                            });
                        require(
                            (tag == "Ok" || tag == "Err") && is_local(loc),
                            format!("{method}/{block}: bad Result {line}"),
                        );
                        let b = match values.get(loc) {
                            Some(BoolVal::Bool(b)) => *b,
                            _ => fail("the public result must contain a bool"),
                        };
                        values.insert(dst.into(), BoolVal::Public(tag.into(), b));
                    } else if let Some((call_part, term_part)) = rhs.split_once(") -> [return: ") {
                        let (normal, unwind) = term_part
                            .strip_suffix(']')
                            .and_then(|s| s.split_once(", unwind: "))
                            .unwrap_or_else(|| fail(format!("{method}/{block}: bad call {line}")));
                        require(
                            is_bb(normal) && is_bb(unwind),
                            format!("{method}/{block}: bad call {line}"),
                        );
                        let (callee, operands) = call_part
                            .split_once('(')
                            .unwrap_or_else(|| fail(format!("{method}/{block}: bad call {line}")));
                        let mut args = Vec::new();
                        for operand in operands.split(", ") {
                            let loc = operand
                                .strip_prefix("move ")
                                .filter(|s| is_local(s))
                                .unwrap_or_else(|| {
                                    fail(format!("unexpected {callee} argument {operand}"))
                                });
                            args.push(
                                values
                                    .get(loc)
                                    .cloned()
                                    .unwrap_or_else(|| fail(format!("{method}: missing {loc}"))),
                            );
                        }
                        require(
                            last && blocks
                                .get(unwind)
                                .is_some_and(|b| b.as_slice() == ["resume;"]),
                            format!("{callee}: extra cleanup access"),
                        );
                        if callee == "UnsafeCell::<Align1<u8>>::get" {
                            require(
                                args == [BoolVal::Str("receiver-cell")],
                                "wrong UnsafeCell field",
                            );
                            values.insert(dst.into(), BoolVal::Str("raw-receiver"));
                        } else if callee == "ptr::mut_ptr::<impl *mut Align1<u8>>::cast::<u8>" {
                            require(
                                args == [BoolVal::Str("raw-receiver")],
                                "cast changed slot identity",
                            );
                            values.insert(dst.into(), BoolVal::Str("byte-slot"));
                        } else {
                            let expected_callee = format!("atomic_{method}::<u8>");
                            let expected_args = vec![
                                BoolVal::Str("byte-slot"),
                                BoolVal::Byte("expected"),
                                BoolVal::Byte("replacement"),
                                BoolVal::Str("success"),
                                BoolVal::Str("failure"),
                            ];
                            require(
                                callee == expected_callee && args == expected_args,
                                format!("{method}: wrong CAS helper, slot, operand or Ordering"),
                            );
                            values.insert(dst.into(), BoolVal::Helper(outcome.into(), old));
                        }
                        calls.push(callee.to_string());
                        next_block = Some(normal.to_string());
                        break;
                    } else {
                        fail(format!("{method}/{block}: unsupported assignment {line}"));
                    }
                    require(
                        !last,
                        format!("{method}: block lacks a recognized terminator"),
                    );
                    continue;
                }
            }
            if let Some(bb) = line
                .strip_prefix("goto -> ")
                .and_then(|s| s.strip_suffix(';'))
            {
                require(last && is_bb(bb), "nonterminal goto");
                next_block = Some(bb.to_string());
                break;
            } else if let Some(rest) = line
                .strip_prefix("switchInt(move ")
                .and_then(|s| s.strip_suffix("];"))
            {
                let (loc, branches) = rest
                    .split_once(") -> [")
                    .unwrap_or_else(|| fail(format!("{method}/{block}: bad switchInt {line}")));
                require(last && is_local(loc), "nonterminal switch");
                let key = match values.get(loc) {
                    Some(BoolVal::U8(n)) => n.to_string(),
                    _ => fail(format!("{method}/{block}: non-u8 switch value {loc}")),
                };
                let targets = parse_switch_targets(branches);
                let tgt = targets
                    .into_iter()
                    .find(|(k, _)| k == &key)
                    .map(|(_, v)| v)
                    .unwrap_or_else(|| {
                        fail(format!("{method}/{block}: missing switch target {key}"))
                    });
                next_block = Some(tgt);
                break;
            } else if let Some(real) = line
                .strip_prefix("falseEdge -> [real: ")
                .and_then(|s| s.strip_suffix("];"))
                .and_then(|s| s.split_once(", imaginary: "))
                .filter(|(r, i)| is_bb(r) && is_bb(i))
                .map(|(r, _)| r)
            {
                require(last, "nonterminal falseEdge");
                next_block = Some(real.to_string());
                break;
            } else if let Some(loc) = line
                .strip_prefix("PlaceMention(")
                .and_then(|s| s.strip_suffix(");"))
                .filter(|s| is_local(s))
            {
                require(
                    !last && values.get(loc) == Some(&BoolVal::Helper(outcome.into(), old)),
                    "unexpected place mention",
                );
            } else if line == "return;" {
                require(
                    last && values.get("_0") == Some(&BoolVal::Public(outcome.into(), old != 0)),
                    format!("{method}: incorrect public return"),
                );
                let expected_calls = vec![
                    "UnsafeCell::<Align1<u8>>::get".to_string(),
                    "ptr::mut_ptr::<impl *mut Align1<u8>>::cast::<u8>".to_string(),
                    format!("atomic_{method}::<u8>"),
                ];
                require(
                    calls == expected_calls,
                    format!("{method}: wrong number or order of calls"),
                );
                return;
            } else {
                fail(format!("{method}/{block}: unsupported operation {line}"));
            }
        }
        block = next_block.unwrap_or_else(|| fail(format!("{method}/{block}: missing terminator")));
    }
    fail(format!("{method}: loop before the terminal return"));
}

fn cmd_mir(mir_dir: &Path, target: &str, owners_out: &Path) {
    // 1. Discover Atomic<T>::from_ptr impl owners
    let mut owners: BTreeMap<String, String> = BTreeMap::new();
    for entry in fs::read_dir(mir_dir).unwrap_or_else(|e| fail(format!("read_dir: {e}"))) {
        let path = entry.unwrap().path();
        let fname = path.file_name().unwrap().to_string_lossy();
        if fname.starts_with("core.sync-atomic-{impl#")
            && fname.ends_with("}-from_ptr.built.after.mir")
        {
            let text = read_text(&path);
            if let Some(pos) = text.find("::from_ptr(_1: *mut ") {
                let after = &text[pos + "::from_ptr(_1: *mut ".len()..];
                if let Some((ty, rest)) = after.split_once(") -> &Atomic<") {
                    if rest.starts_with(&format!("{ty}>")) {
                        let impl_id = fname.split('-').nth(2).unwrap().to_string();
                        require(
                            !owners.contains_key(ty),
                            format!("duplicate atomic impl for {ty}"),
                        );
                        owners.insert(ty.to_string(), impl_id);
                    }
                }
            }
        }
    }
    let mut expected: BTreeSet<&str> = [
        "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "isize", "usize", "bool", "*mut T",
    ]
    .into_iter()
    .collect();
    if target == "aarch64-unknown-linux-gnu" {
        expected.insert("i128");
        expected.insert("u128");
    }
    let actual: BTreeSet<&str> = owners.keys().map(String::as_str).collect();
    require(
        actual == expected,
        format!("unexpected enabled impls: {:?}", owners),
    );
    let mut tsv = String::new();
    for (k, v) in &owners {
        tsv.push_str(&format!("{k}\t{v}\n"));
    }
    fs::write(owners_out, tsv).unwrap_or_else(|e| fail(format!("write owners: {e}")));

    // 2. EMULATE_ATOMIC_BOOL must be false
    let emulate = mir_blocks(&mir_dir.join("core.sync-atomic-EMULATE_ATOMIC_BOOL.built.after.mir"));
    let expected_emulate = BTreeMap::from([(
        "bb0".to_string(),
        vec!["_0 = const false;".to_string(), "return;".to_string()],
    )]);
    require(
        emulate == expected_emulate,
        "native byte CAS required (EMULATE_ATOMIC_BOOL != false)",
    );

    // 3. Atomic<bool>::as_ptr
    let as_ptr_path = mir_dir.join("core.sync-atomic-{impl#4}-as_ptr.built.after.mir");
    require(
        read_text(&as_ptr_path).contains("::as_ptr(_1: &Atomic<bool>) -> *mut bool"),
        "wrong Bool slot signature",
    );
    let expected_as_ptr = BTreeMap::from([
        (
            "bb0".into(),
            vec![
                "_3 = &((*_1).0: cell::UnsafeCell<sync::atomic::private::Align1<u8>>);".into(),
                "_2 = UnsafeCell::<Align1<u8>>::get(move _3) -> [return: bb1, unwind: bb3];".into(),
            ],
        ),
        (
            "bb1".into(),
            vec!["_0 = ptr::mut_ptr::<impl *mut Align1<u8>>::cast::<bool>(move _2) -> [return: bb2, unwind: bb3];".into()],
        ),
        ("bb2".into(), vec!["return;".into()]),
        ("bb3".into(), vec!["resume;".into()]),
    ]);
    require(
        mir_blocks(&as_ptr_path) == expected_as_ptr,
        "as_ptr did not return the first field's original slot",
    );

    // 4. fetch_ptr_add, fetch_ptr_sub, mem::size_of, usize::wrapping_mul
    for method in ["fetch_ptr_add", "fetch_ptr_sub"] {
        let op = method.rsplit('_').next().unwrap();
        let file = mir_dir.join(format!(
            "core.sync-atomic-{{impl#5}}-{method}.built.after.mir"
        ));
        require(
            read_text(&file).contains(&format!(
                "::{method}(_1: &Atomic<*mut T>, _2: usize, _3: atomic::Ordering) -> *mut T"
            )),
            format!("{method}: unexpected receiver or operand"),
        );
        let expected_blocks = BTreeMap::from([
            (
                "bb0".into(),
                vec![
                    "_4 = &(*_1);".into(),
                    "_6 = copy _2;".into(),
                    "_7 = mem::size_of::<T>() -> [return: bb1, unwind: bb4];".into(),
                ],
            ),
            (
                "bb1".into(),
                vec!["_5 = num::<impl usize>::wrapping_mul(move _6, move _7) -> [return: bb2, unwind: bb4];".into()],
            ),
            (
                "bb2".into(),
                vec![
                    "_8 = copy _3;".into(),
                    format!("_0 = Atomic::<*mut T>::fetch_byte_{op}(move _4, move _5, move _8) -> [return: bb3, unwind: bb4];"),
                ],
            ),
            ("bb3".into(), vec!["return;".into()]),
            ("bb4".into(), vec!["resume;".into()]),
        ]);
        require(
            mir_blocks(&file) == expected_blocks,
            format!("{method}: extra access or altered byte-method edge"),
        );
        println!("{}", file.file_name().unwrap().to_string_lossy());
    }
    let size_file = mir_dir.join("core.mem-size_of.runtime-post-cleanup.after.mir");
    require(
        read_text(&size_file).contains("fn mem::size_of() -> usize {"),
        "unexpected size_of signature",
    );
    require(
        mir_blocks(&size_file)
            == BTreeMap::from([(
                "bb0".into(),
                vec![
                    "_0 = const <T as mem::SizedTypeProperties>::SIZE;".into(),
                    "return;".into(),
                ],
            )]),
        "size_of is not a single type-associated constant",
    );
    println!("{}", size_file.file_name().unwrap().to_string_lossy());

    let mut muls: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(mir_dir).unwrap() {
        let p = entry.unwrap().path();
        let name = p.file_name().unwrap().to_string_lossy();
        if name.starts_with("core.num-")
            && name.ends_with("-wrapping_mul.runtime-post-cleanup.after.mir")
        {
            let text = read_text(&p);
            if text.lines().any(|l| {
                l.starts_with("fn num::<impl ")
                    && l.ends_with(">::wrapping_mul(_1: usize, _2: usize) -> usize {")
            }) {
                muls.push(p);
            }
        }
    }
    require(
        muls.len() == 1,
        format!(
            "expected 1 usize::wrapping_mul MIR file, found {}",
            muls.len()
        ),
    );
    let mul = &muls[0];
    require(
        mir_blocks(mul)
            == BTreeMap::from([(
                "bb0".into(),
                vec![
                    "_3 = copy _1;".into(),
                    "_4 = copy _2;".into(),
                    "_0 = Mul(move _3, move _4);".into(),
                    "return;".into(),
                ],
            )]),
        "usize::wrapping_mul must be a local multiplication with no call, unwind or shared access",
    );
    println!("{}", mul.file_name().unwrap().to_string_lossy());

    // 5. Native Bool CAS symbolic trace across all 8 (Ok/Err) x (0/1) outcomes
    for method in ["compare_exchange", "compare_exchange_weak"] {
        let file = mir_dir.join(format!(
            "core.sync-atomic-{{impl#4}}-{method}.built.after.mir"
        ));
        require(
            read_text(&file).contains(&format!(
                "::{method}(_1: &Atomic<bool>, _2: bool, _3: bool, _4: atomic::Ordering, _5: atomic::Ordering) -> result::Result<bool, bool>"
            )),
            "wrong public signature",
        );
        let blocks = mir_blocks(&file);
        for outcome in ["Ok", "Err"] {
            for old in [0u8, 1u8] {
                trace_bool_cas(&blocks, method, outcome, old);
                println!(
                    "{method}\t{outcome}\t{old}\t{}\tsame-slot\toriginal-orderings\tcleanup-resumes",
                    u8::from(old != 0)
                );
            }
        }
    }
}

fn check_intrinsic_site(
    calls: &HashMap<(String, String), Vec<String>>,
    helper: &str,
    intrinsic: &str,
    order: &str,
) -> String {
    let want: Vec<String> = order.split('/').map(String::from).collect();
    let matches: Vec<&String> = calls
        .get(&(
            format!("{PREFIX}{helper}"),
            format!("intrinsics::{intrinsic}"),
        ))
        .into_iter()
        .flatten()
        .filter(|e| extract_atomic_orderings(e) == want)
        .collect();
    require(
        matches.len() == 1,
        format!("missing unique {helper} -> {intrinsic}/{order}"),
    );
    matches[0].clone()
}

fn check_path(
    functions: &HashSet<String>,
    calls: &HashMap<(String, String), Vec<String>>,
    owner: &str,
    scalar: &str,
    method: &str,
    helper: &str,
    intrinsic: &str,
    order: &str,
) {
    let qualified = format!("{PREFIX}{helper}");
    let fn_name = format!("{PREFIX}Atomic::<{scalar}>::{method}");
    require(
        functions.contains(&fn_name) && functions.contains(&qualified),
        format!("unchecked body in {fn_name} -> {qualified}"),
    );
    let edge_list = calls
        .get(&(format!("{PREFIX}{owner}::{method}"), qualified.clone()))
        .unwrap_or_else(|| {
            fail(format!(
                "missing call edge {owner}::{method} -> {qualified}"
            ))
        });
    require(
        edge_list.len() == 1,
        format!("expected 1 call edge for {owner}::{method} -> {qualified}"),
    );
    let public = &edge_list[0];
    let args = match method {
        "store" | "load" => format!("{scalar}, false"),
        "swap" | "compare_exchange" | "compare_exchange_weak" | "fetch_max" | "fetch_min" => {
            scalar.to_string()
        }
        _ => format!(
            "{scalar}, {}",
            if scalar == "*mut T" { "usize" } else { scalar }
        ),
    };
    require(
        public.contains(&format!("{helper}::<{args}>")),
        format!("wrong slot or operand in {public}"),
    );
    let call = check_intrinsic_site(calls, helper, intrinsic, order);
    if method == "store" || method == "load" {
        require(
            call.ends_with(", VOLATILE>}"),
            format!("altered volatile forwarding in {call}"),
        );
    }
}

fn canonical_ordering_token(tok: &str) -> &'static str {
    match tok {
        "relaxed" => "Relaxed",
        "acquire" => "Acquire",
        "release" => "Release",
        "acqrel" => "AcqRel",
        "seqcst" => "SeqCst",
        other => fail(format!(
            "unknown ordering token in challenge entry: {other}"
        )),
    }
}

fn expected_from_challenge_entry(entry: &str) -> (String, String) {
    let parts: Vec<&str> = entry.split('_').collect();
    require(
        parts.first().copied() == Some("atomic"),
        format!("unexpected challenge entry {entry}"),
    );
    match parts.as_slice() {
        ["atomic", op, o1] => (
            format!("atomic_{op}"),
            canonical_ordering_token(o1).to_string(),
        ),
        ["atomic", op @ ("cxchg" | "cxchgweak"), o1, o2] => (
            format!("atomic_{op}"),
            format!(
                "{}/{}",
                canonical_ordering_token(o1),
                canonical_ordering_token(o2)
            ),
        ),
        _ => fail(format!("unexpected challenge entry format: {entry}")),
    }
}

fn extract_local_refs(expr: &str) -> Vec<&str> {
    let bytes = expr.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'_' {
            let prev_ident =
                i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if !prev_ident {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                let next_ident =
                    j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_');
                if j > i + 1 && !next_ident {
                    out.push(&expr[i..j]);
                    i = j;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

fn split_call_terminator(rhs: &str) -> Option<(&str, &str, Option<&str>)> {
    let (call_part, term_part) = rhs.split_once(") -> [return: ")?;
    let inner = term_part.strip_suffix(']')?;
    if let Some((ret_bb, unw_bb)) = inner.split_once(", unwind: ") {
        Some((call_part, ret_bb, Some(unw_bb)))
    } else if let Some((ret_bb, unw_tail)) = inner.split_once(", unwind ") {
        if unw_tail == "continue" || unw_tail == "unreachable" || unw_tail.starts_with("terminate(")
        {
            Some((call_part, ret_bb, None))
        } else {
            None
        }
    } else {
        None
    }
}

fn split_call_callee_operands(call_part: &str) -> Option<(&str, &str)> {
    let mut angle = 0usize;
    let bytes = call_part.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'<' => angle += 1,
            b'>' => {
                if !(i > 0 && bytes[i - 1] == b'-') {
                    angle = angle.saturating_sub(1);
                }
            }
            b'(' if angle == 0 => return Some((&call_part[..i], &call_part[i + 1..])),
            _ => {}
        }
    }
    None
}

fn extract_mir_callee_base(raw_callee: &str) -> &str {
    let callee_no_pref = raw_callee.strip_prefix("atomic::").unwrap_or(raw_callee);
    if let Some((before_gen, _)) = callee_no_pref.split_once("::<") {
        if let Some((_, after_gen)) = callee_no_pref.rsplit_once(">::") {
            after_gen.split_once("::<").map_or(after_gen, |(b, _)| b)
        } else {
            before_gen.rsplit_once("::").map_or(before_gen, |(_, b)| b)
        }
    } else {
        callee_no_pref
            .rsplit_once("::")
            .map_or(callee_no_pref, |(_, b)| b)
    }
}

/// Strict exact-callee matcher for the single allowed atomic helper called by a public method.
/// Rejects arbitrary free functions sharing only the final identifier suffix (e.g. `fallback::fetch_xor`)
/// and verifies exact argument arity.
fn match_expected_atomic_helper<'a>(
    raw_callee: &str,
    scalar: &str,
    method: &str,
    allowed_helpers: &[&'a str],
    arg_count: usize,
) -> Option<&'a str> {
    let expected_arity = match method {
        "load" => 2,
        "compare_exchange" | "compare_exchange_weak" => 5,
        _ => 3,
    };
    if arg_count != expected_arity {
        return None;
    }
    let stripped = raw_callee.strip_prefix("atomic::").unwrap_or(raw_callee);
    for &helper in allowed_helpers {
        if helper.starts_with("atomic_") {
            if stripped.starts_with(&format!("{helper}::<")) {
                return Some(helper);
            }
        } else if scalar == "bool" && raw_callee == format!("Atomic::<bool>::{helper}") {
            return Some(helper);
        }
    }
    None
}

/// Strict allowlist of pure, non-atomic address-computation helpers that legitimate
/// `core::sync::atomic` public methods may call alongside their single atomic helper.
/// Any other call (including `store_volatile`, `load_volatile`, indirect calls, or
/// unknown helper wrappers) is rejected fail-closed.
fn is_pure_address_helper(raw_callee: &str) -> bool {
    (raw_callee.starts_with("Atomic::<") && raw_callee.ends_with(">::as_ptr"))
        || (raw_callee.starts_with("UnsafeCell::<") && raw_callee.ends_with(">::get"))
        || (raw_callee.starts_with("ptr::mut_ptr::<impl *mut ")
            && raw_callee.contains(">::cast::<"))
}

fn check_public_ordering_forwarding(
    mir_dir: &Path,
    owner: &str,
    scalar: &str,
    method: &str,
    helpers_spec: &str,
) {
    let allowed_helpers: Vec<&str> = helpers_spec.split('|').collect();
    let file = mir_dir.join(format!("core.sync-atomic-{owner}-{method}.built.after.mir"));
    let inputs = extract_ordering_inputs(&file);
    let expected_inputs = if matches!(method, "compare_exchange" | "compare_exchange_weak") {
        2
    } else {
        1
    };
    require(
        inputs.len() == expected_inputs,
        format!(
            "Atomic::<{scalar}>::{method}: expected {expected_inputs} Ordering parameters, found {}",
            inputs.len()
        ),
    );
    let blocks = mir_blocks(&file);

    // Flow-insensitive address-taken set: any local whose address/reference is taken anywhere
    // in the function (e.g. `&o`, `&mut o`, `&raw mut o`, `&raw const o`) may be aliased and
    // mutated through a pointer, so it can NEVER be trusted as an unmodified Ordering source.
    let mut addr_taken: HashSet<String> = HashSet::new();
    for stmts in blocks.values() {
        for line in stmts {
            if let Some((_, rhs)) = line.strip_suffix(';').and_then(|s| s.split_once(" = ")) {
                if rhs.contains('&') {
                    for loc in extract_local_refs(rhs) {
                        addr_taken.insert(loc.to_string());
                    }
                }
            }
        }
    }

    let initial_ord: BTreeMap<String, usize> = inputs
        .iter()
        .enumerate()
        .filter(|(_, loc)| !addr_taken.contains(loc.as_str()))
        .map(|(idx, loc)| (loc.clone(), idx))
        .collect();

    type StateKey = (String, bool, usize, Vec<(String, usize)>, Vec<String>);

    #[allow(clippy::too_many_arguments)]
    fn visit(
        blocks: &BTreeMap<String, Vec<String>>,
        addr_taken: &HashSet<String>,
        block: &str,
        scalar: &str,
        method: &str,
        allowed_helpers: &[&str],
        expected_inputs: usize,
        unwind_mode: bool,
        mut seen_helper: usize,
        mut ord_origin: BTreeMap<String, usize>,
        mut emulate_locals: BTreeSet<String>,
        active: &mut HashSet<String>,
        memo: &mut HashSet<StateKey>,
    ) {
        let key: StateKey = (
            block.to_string(),
            unwind_mode,
            seen_helper,
            ord_origin.iter().map(|(k, v)| (k.clone(), *v)).collect(),
            emulate_locals.iter().cloned().collect(),
        );
        if memo.contains(&key) {
            return;
        }
        require(
            !active.contains(block),
            format!("Atomic::<{scalar}>::{method}: loop at {block}"),
        );
        let stmts = blocks.get(block).unwrap_or_else(|| {
            fail(format!(
                "Atomic::<{scalar}>::{method}: missing block {block}"
            ))
        });
        active.insert(block.to_string());
        for line in stmts {
            // Non-assignment MIR statements that mutate/deinit places or are opaque.
            if line.starts_with("asm!(") {
                fail(format!(
                    "Atomic::<{scalar}>::{method}/{block}: unsupported asm statement {line}"
                ));
            }
            if let Some(rest) = line
                .strip_prefix("discriminant(")
                .or_else(|| line.strip_prefix("SetDiscriminant("))
                .or_else(|| line.strip_prefix("Deinit("))
            {
                for loc in extract_local_refs(rest) {
                    ord_origin.remove(loc);
                    emulate_locals.remove(loc);
                }
                continue;
            }
            if line.starts_with("FakeRead(")
                || line.starts_with("AscribeUserType(")
                || line.starts_with("PlaceMention(")
                || line.starts_with("Retag(")
                || line == "nop;"
                || line.starts_with("Coverage::")
                || line == "ConstEvalCounter;"
            {
                continue;
            }
            if let Some((lhs, rhs)) = line.strip_suffix(';').and_then(|s| s.split_once(" = ")) {
                if let Some((call_part, ret_bb, unw_bb)) = split_call_terminator(rhs) {
                    require(
                        is_local(lhs),
                        format!("Atomic::<{scalar}>::{method}/{block}: non-local call dst {lhs}"),
                    );
                    require(is_bb(ret_bb), format!("bad return bb {ret_bb}"));
                    let (raw_callee, operands) = split_call_callee_operands(call_part)
                        .unwrap_or_else(|| {
                            fail(format!(
                                "Atomic::<{scalar}>::{method}/{block}: bad call {line}"
                            ))
                        });
                    require(
                        !unwind_mode,
                        format!(
                            "Atomic::<{scalar}>::{method}: unexpected call {raw_callee} on unwind path at {block}"
                        ),
                    );
                    let args: Vec<&str> = if operands.is_empty() {
                        Vec::new()
                    } else {
                        operands.split(", ").collect()
                    };
                    if let Some(matched_helper) = match_expected_atomic_helper(
                        raw_callee,
                        scalar,
                        method,
                        allowed_helpers,
                        args.len(),
                    ) {
                        require(
                            seen_helper == 0,
                            format!(
                                "Atomic::<{scalar}>::{method}: multiple helper calls on path (second call {matched_helper} at {block})"
                            ),
                        );
                        require(
                            args.len() >= expected_inputs,
                            format!(
                                "Atomic::<{scalar}>::{method}: too few args to {matched_helper}: {operands}"
                            ),
                        );
                        let ord_args = &args[args.len() - expected_inputs..];
                        for (idx, op) in ord_args.iter().enumerate() {
                            let origin = strip_move_or_copy(op)
                                .filter(|s| is_local(s))
                                .and_then(|loc| ord_origin.get(loc).copied());
                            require(
                                origin == Some(idx),
                                format!(
                                    "Atomic::<{scalar}>::{method} did not forward Ordering parameter #{idx} unmodified to {matched_helper} (operand: {op})"
                                ),
                            );
                        }
                        seen_helper += 1;
                    } else if !is_pure_address_helper(raw_callee) {
                        fail(format!(
                            "Atomic::<{scalar}>::{method}: unapproved extra call {raw_callee} at {block}"
                        ));
                    }
                    ord_origin.remove(lhs);
                    emulate_locals.remove(lhs);
                    visit(
                        blocks,
                        addr_taken,
                        ret_bb,
                        scalar,
                        method,
                        allowed_helpers,
                        expected_inputs,
                        unwind_mode,
                        seen_helper,
                        ord_origin.clone(),
                        emulate_locals.clone(),
                        active,
                        memo,
                    );
                    if let Some(ubb) = unw_bb {
                        require(is_bb(ubb), format!("bad unwind bb {ubb}"));
                        visit(
                            blocks,
                            addr_taken,
                            ubb,
                            scalar,
                            method,
                            allowed_helpers,
                            expected_inputs,
                            true,
                            seen_helper,
                            ord_origin,
                            emulate_locals,
                            active,
                            memo,
                        );
                    }
                    active.remove(block);
                    memo.insert(key);
                    return;
                }
                if is_local(lhs) {
                    if rhs == "const sync::atomic::EMULATE_ATOMIC_BOOL" && !addr_taken.contains(lhs)
                    {
                        ord_origin.remove(lhs);
                        emulate_locals.insert(lhs.to_string());
                    } else if let Some(src) = strip_move_or_copy(rhs).filter(|s| is_local(s)) {
                        if !addr_taken.contains(lhs) {
                            if let Some(&orig) = ord_origin.get(src) {
                                ord_origin.insert(lhs.to_string(), orig);
                            } else {
                                ord_origin.remove(lhs);
                            }
                            if emulate_locals.contains(src) {
                                emulate_locals.insert(lhs.to_string());
                            } else {
                                emulate_locals.remove(lhs);
                            }
                        } else {
                            ord_origin.remove(lhs);
                            emulate_locals.remove(lhs);
                        }
                    } else {
                        ord_origin.remove(lhs);
                        emulate_locals.remove(lhs);
                    }
                } else {
                    // Projected or dereferenced LHS (e.g. `(*_4) = ...`, `(_3.0) = ...`).
                    for loc in extract_local_refs(lhs) {
                        ord_origin.remove(loc);
                        emulate_locals.remove(loc);
                    }
                }
                continue;
            }
            if let Some(rest) = line
                .strip_prefix("drop(")
                .and_then(|s| s.strip_suffix("];"))
            {
                require(
                    !unwind_mode,
                    format!(
                        "Atomic::<{scalar}>::{method}/{block}: drop on unwind path is forbidden: {line}"
                    ),
                );
                if let Some((_place, term_part)) = rest.split_once(") -> [return: ") {
                    let (ret_bb, unw_bb) = if let Some((r, u)) = term_part.split_once(", unwind: ")
                    {
                        (r, Some(u))
                    } else if let Some((r, _)) = term_part.split_once(", unwind ") {
                        (r, None)
                    } else {
                        fail(format!(
                            "Atomic::<{scalar}>::{method}/{block}: bad drop {line}"
                        ));
                    };
                    require(is_bb(ret_bb), format!("bad drop return bb {ret_bb}"));
                    visit(
                        blocks,
                        addr_taken,
                        ret_bb,
                        scalar,
                        method,
                        allowed_helpers,
                        expected_inputs,
                        unwind_mode,
                        seen_helper,
                        ord_origin.clone(),
                        emulate_locals.clone(),
                        active,
                        memo,
                    );
                    if let Some(ubb) = unw_bb {
                        require(is_bb(ubb), format!("bad drop unwind bb {ubb}"));
                        visit(
                            blocks,
                            addr_taken,
                            ubb,
                            scalar,
                            method,
                            allowed_helpers,
                            expected_inputs,
                            true,
                            seen_helper,
                            ord_origin,
                            emulate_locals,
                            active,
                            memo,
                        );
                    }
                    active.remove(block);
                    memo.insert(key);
                    return;
                }
            }
            if let Some(rest) = line
                .strip_prefix("falseUnwind -> [real: ")
                .and_then(|s| s.strip_suffix("];"))
            {
                let (real_bb, unw_bb) = if let Some((r, u)) = rest.split_once(", unwind: ") {
                    (r, Some(u))
                } else if let Some((r, _)) = rest.split_once(", unwind ") {
                    (r, None)
                } else {
                    fail(format!(
                        "Atomic::<{scalar}>::{method}/{block}: bad falseUnwind {line}"
                    ));
                };
                require(is_bb(real_bb), format!("bad falseUnwind real bb {real_bb}"));
                visit(
                    blocks,
                    addr_taken,
                    real_bb,
                    scalar,
                    method,
                    allowed_helpers,
                    expected_inputs,
                    unwind_mode,
                    seen_helper,
                    ord_origin.clone(),
                    emulate_locals.clone(),
                    active,
                    memo,
                );
                if let Some(ubb) = unw_bb {
                    require(is_bb(ubb), format!("bad falseUnwind unwind bb {ubb}"));
                    visit(
                        blocks,
                        addr_taken,
                        ubb,
                        scalar,
                        method,
                        allowed_helpers,
                        expected_inputs,
                        true,
                        seen_helper,
                        ord_origin,
                        emulate_locals,
                        active,
                        memo,
                    );
                }
                active.remove(block);
                memo.insert(key);
                return;
            }
            if let Some(next) = parse_goto_or_false_edge(line) {
                visit(
                    blocks,
                    addr_taken,
                    next,
                    scalar,
                    method,
                    allowed_helpers,
                    expected_inputs,
                    unwind_mode,
                    seen_helper,
                    ord_origin,
                    emulate_locals,
                    active,
                    memo,
                );
                active.remove(block);
                memo.insert(key);
                return;
            }
            if let Some(rest) = line
                .strip_prefix("switchInt(")
                .and_then(|s| s.strip_suffix("];"))
            {
                if let Some((cond, branches)) = rest.split_once(") -> [") {
                    let loc = strip_move_or_copy(cond)
                        .filter(|s| is_local(s))
                        .unwrap_or_else(|| {
                            fail(format!(
                                "Atomic::<{scalar}>::{method}/{block}: bad switchInt {line}"
                            ))
                        });
                    let targets = parse_switch_targets(branches);
                    if emulate_locals.contains(loc) {
                        let tgt = targets
                            .into_iter()
                            .find(|(k, _)| k == "0")
                            .map(|(_, v)| v)
                            .unwrap_or_else(|| {
                                fail(format!(
                                    "Atomic::<{scalar}>::{method}/{block}: missing false branch"
                                ))
                            });
                        visit(
                            blocks,
                            addr_taken,
                            &tgt,
                            scalar,
                            method,
                            allowed_helpers,
                            expected_inputs,
                            unwind_mode,
                            seen_helper,
                            ord_origin,
                            emulate_locals,
                            active,
                            memo,
                        );
                    } else {
                        for (_, tgt) in targets {
                            visit(
                                blocks,
                                addr_taken,
                                &tgt,
                                scalar,
                                method,
                                allowed_helpers,
                                expected_inputs,
                                unwind_mode,
                                seen_helper,
                                ord_origin.clone(),
                                emulate_locals.clone(),
                                active,
                                memo,
                            );
                        }
                    }
                    active.remove(block);
                    memo.insert(key);
                    return;
                }
            }
            if line == "return;" {
                require(
                    !unwind_mode,
                    format!("Atomic::<{scalar}>::{method}/{block}: unwind path returned normally"),
                );
                require(
                    seen_helper == 1,
                    format!(
                        "Atomic::<{scalar}>::{method}: path returned after {seen_helper} calls to {:?} (expected 1)",
                        allowed_helpers
                    ),
                );
                active.remove(block);
                memo.insert(key);
                return;
            }
            if line == "resume;" {
                require(
                    unwind_mode,
                    format!("Atomic::<{scalar}>::{method}/{block}: normal path reached resume"),
                );
                active.remove(block);
                memo.insert(key);
                return;
            }
            if line == "unreachable;" {
                require(
                    unwind_mode,
                    format!(
                        "Atomic::<{scalar}>::{method}/{block}: normal path reached unreachable"
                    ),
                );
                active.remove(block);
                memo.insert(key);
                return;
            }
            fail(format!(
                "Atomic::<{scalar}>::{method}/{block}: unrecognized MIR statement {line}"
            ));
        }
        fail(format!(
            "Atomic::<{scalar}>::{method}/{block}: missing terminator"
        ));
    }

    let mut active = HashSet::new();
    let mut memo = HashSet::new();
    visit(
        &blocks,
        &addr_taken,
        "bb0",
        scalar,
        method,
        &allowed_helpers,
        expected_inputs,
        false,
        0,
        initial_ord,
        BTreeSet::new(),
        &mut active,
        &mut memo,
    );
}

fn validate_manifest_entries(
    pkg_dir: &Path,
    book_md: &Path,
) -> (
    Vec<HashMap<String, String>>,
    Vec<HashMap<String, String>>,
    String,
) {
    let cases = parse_tsv(&pkg_dir.join("intrinsic-manifest.tsv"));
    let permissions = parse_tsv(&pkg_dir.join("permission-inventory.tsv"));
    let unique_entries: HashSet<&str> = cases
        .iter()
        .map(|r| r["challenge_entry"].as_str())
        .collect();
    require(
        cases.len() == 91 && permissions.len() == 91 && unique_entries.len() == 91,
        "Part 3 identities",
    );
    let part2_helpers: BTreeSet<&str> = cases
        .iter()
        .filter(|r| r["listed_part2"] == "yes")
        .map(|r| r["unsafe_helper"].as_str())
        .collect();
    require(part2_helpers.len() == 14, "Part 2 helpers");

    let book = read_text(book_md);
    let part2_sec = book
        .split_once("Write and verify safety contracts for the unsafe functions:")
        .and_then(|(_, r)| r.split_once("##### Panicking"))
        .map(|(s, _)| s)
        .unwrap_or_else(|| fail("failed to parse Part 2 from challenge doc"));
    let table_sec = book
        .split_once("| Operations")
        .and_then(|(_, r)| r.split_once("## List of UBs"))
        .map(|(s, _)| s)
        .unwrap_or_else(|| fail("failed to parse Part 3 table from challenge doc"));

    let mut book_helpers = BTreeSet::new();
    for line in part2_sec.lines() {
        if let Some(name) = line.strip_prefix("- `").and_then(|s| s.strip_suffix('`')) {
            if name.starts_with("atomic_") && is_ident(name) {
                book_helpers.insert(name);
            }
        }
    }
    require(part2_helpers == book_helpers, "Challenge helper list");

    let mut book_entries = Vec::new();
    let mut rest = table_sec;
    while let Some(i) = rest.find("`atomic_") {
        let after = &rest[i + 1..];
        if let Some(j) = after.find('`') {
            let cand = &after[..j];
            if is_ident(cand) {
                book_entries.push(cand);
            }
            rest = &after[j + 1..];
        } else {
            break;
        }
    }
    let manifest_entries: Vec<&str> = cases
        .iter()
        .map(|r| r["challenge_entry"].as_str())
        .collect();
    require(manifest_entries == book_entries, "Challenge intrinsic list");

    let expected_pairs: BTreeSet<(String, String)> = book_entries
        .iter()
        .map(|e| expected_from_challenge_entry(e))
        .collect();
    let mut actual_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    for (case, item) in cases.iter().zip(permissions.iter()) {
        let entry = &case["challenge_entry"];
        let (exp_intr, exp_ord) = expected_from_challenge_entry(entry);
        require(
            case["compiler_intrinsic"] == exp_intr && case["ordering"] == exp_ord,
            format!(
                "manifest entry {entry} mismatch: expected ({exp_intr}, {exp_ord}), got ({}, {})",
                case["compiler_intrinsic"], case["ordering"]
            ),
        );
        require(
            entry == &item["entry"]
                && case["unsafe_helper"] == item["helper"]
                && case["compiler_intrinsic"] == item["intrinsic"]
                && case["ordering"] == item["ordering"]
                && case["listed_part2"] == item["part2_required"],
            format!("manifest mismatch for {entry}"),
        );
        actual_pairs.insert((exp_intr, exp_ord));
    }
    require(
        actual_pairs.len() == 91 && actual_pairs == expected_pairs,
        format!(
            "expected 91 distinct (intrinsic, ordering) pairs, got {}",
            actual_pairs.len()
        ),
    );
    (cases, permissions, book)
}

fn cmd_inventory(
    target: &str,
    mir_dir: &Path,
    owners_file: &Path,
    records_dir: &Path,
    pkg_dir: &Path,
    book_md: &Path,
) {
    let owners = parse_owners(owners_file);
    let (cases, permissions, book) = validate_manifest_entries(pkg_dir, book_md);
    check_routes(mir_dir, &cases);

    let families = ["access", "rmw", "pointer-access", "pointer-rmw", "u32"];
    let mut parsed: HashMap<
        &str,
        (
            HashSet<String>,
            HashMap<(String, String), Vec<String>>,
            String,
        ),
    > = HashMap::new();
    let mut all_names: HashSet<String> = HashSet::new();
    for fam in families {
        let fns_text = read_text(&records_dir.join(format!("{fam}.fns")));
        let report_text = read_text(&records_dir.join(format!("{fam}.tsv")));
        let fns: HashSet<String> = fns_text
            .lines()
            .filter(|l| !l.is_empty())
            .map(String::from)
            .collect();
        all_names.extend(fns.iter().cloned());
        let calls = parse_edges(&report_text);
        parsed.insert(fam, (fns, calls, report_text));
    }

    let mut checked_public_order: HashSet<(String, String, String)> = HashSet::new();
    let mut verify_public_order = |owner: &str, scalar: &str, method: &str, helper: &str| {
        let key = (owner.to_string(), method.to_string(), helper.to_string());
        if checked_public_order.insert(key) {
            check_public_ordering_forwarding(mir_dir, owner, scalar, method, helper);
        }
    };

    let integers: BTreeSet<&str> = owners
        .keys()
        .map(String::as_str)
        .filter(|s| *s != "bool" && *s != "*mut T")
        .collect();
    let mut total = 0usize;
    for (case, item) in cases.iter().zip(permissions.iter()) {
        let entry = &case["challenge_entry"];
        let helper = &case["unsafe_helper"];
        let intrinsic = &case["compiler_intrinsic"];
        let order = &case["ordering"];
        require(
            entry == &item["entry"]
                && helper == &item["helper"]
                && intrinsic == &item["intrinsic"]
                && order == &item["ordering"]
                && case["listed_part2"] == item["part2_required"],
            format!("manifest mismatch for {entry}"),
        );
        let method = case["public_method"].rsplit("::").next().unwrap();
        let types: Vec<&str> = item[target].split(',').collect();
        let expected: BTreeSet<&str> = integers
            .iter()
            .copied()
            .filter(|t| {
                if helper == "atomic_umin" || helper == "atomic_umax" {
                    t.starts_with('u')
                } else if helper == "atomic_min" || helper == "atomic_max" {
                    t.starts_with('i')
                } else {
                    true
                }
            })
            .collect();
        let type_set: BTreeSet<&str> = types.iter().copied().collect();
        require(
            type_set == expected && types.len() == expected.len(),
            format!("{entry}: scalar inventory"),
        );
        let fam = if matches!(
            method,
            "load" | "store" | "compare_exchange" | "compare_exchange_weak"
        ) {
            "access"
        } else {
            "rmw"
        };
        let (fns, calls, _) = &parsed[fam];
        for scalar in types {
            verify_public_order(&owners[scalar], scalar, method, helper);
            check_path(
                fns,
                calls,
                &owners[scalar],
                scalar,
                method,
                helper,
                intrinsic,
                order,
            );
            total += 1;
        }
    }
    let expected_total = if target.starts_with("aarch64") {
        972
    } else {
        810
    };
    require(
        total == expected_total,
        format!("integer permission count {total} != {expected_total}"),
    );

    let ptr = "*mut T";
    let (prmw_fns, prmw_calls, _) = &parsed["pointer-rmw"];
    for (method, helper, intrinsic) in [
        ("fetch_byte_add", "atomic_add", "atomic_xadd"),
        ("fetch_byte_sub", "atomic_sub", "atomic_xsub"),
        ("fetch_and", "atomic_and", "atomic_and"),
        ("fetch_or", "atomic_or", "atomic_or"),
        ("fetch_xor", "atomic_xor", "atomic_xor"),
    ] {
        verify_public_order(&owners[ptr], ptr, method, helper);
        for order in ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst"] {
            check_path(
                prmw_fns,
                prmw_calls,
                &owners[ptr],
                ptr,
                method,
                helper,
                intrinsic,
                order,
            );
        }
    }
    let (pacc_fns, pacc_calls, _) = &parsed["pointer-access"];
    for case in &cases {
        let method = case["public_method"].rsplit("::").next().unwrap();
        if matches!(
            method,
            "swap" | "load" | "store" | "compare_exchange" | "compare_exchange_weak"
        ) {
            verify_public_order(&owners[ptr], ptr, method, &case["unsafe_helper"]);
            check_path(
                pacc_fns,
                pacc_calls,
                &owners[ptr],
                ptr,
                method,
                &case["unsafe_helper"],
                &case["compiler_intrinsic"],
                &case["ordering"],
            );
        }
    }
    // Also verify bool public ordering forwarding for all non-CAS methods (CAS already traced in cmd_mir).
    for (method, helper) in [
        ("load", "atomic_load"),
        ("store", "atomic_store"),
        ("swap", "atomic_swap"),
        ("fetch_and", "atomic_and"),
        ("fetch_or", "atomic_or"),
        ("fetch_xor", "atomic_xor"),
        ("fetch_nand", "fetch_xor|swap"),
        ("fetch_not", "fetch_xor"),
    ] {
        verify_public_order(&owners["bool"], "bool", method, helper);
    }

    let part1 = parse_tsv(&pkg_dir.join("part1-manifest.tsv"));
    let p1_types: HashSet<&str> = part1.iter().map(|r| r["required_type"].as_str()).collect();
    require(
        part1.len() == 12 && p1_types.len() == 12,
        "Part 1 identities",
    );
    let mut constructors = Vec::new();
    for line in book.lines() {
        if let Some(name) = line
            .strip_prefix("- `")
            .and_then(|s| s.strip_suffix("::from_ptr`"))
        {
            if name.starts_with("Atomic") && is_ident(name) {
                constructors.push(name);
            }
        }
    }
    let manifest_ctors: Vec<&str> = part1.iter().map(|r| r["required_type"].as_str()).collect();
    require(manifest_ctors == constructors, "Challenge constructor list");
    for item in &part1 {
        if item["target"] != target {
            continue;
        }
        let needle = format!("root\t{}\t", item["production_mir_root"]);
        let has_root = parsed.values().any(|(_, _, r)| r.contains(&needle));
        require(
            has_root && all_names.contains(&item["client"]),
            format!("unverified Part 1 entry {:?}", item),
        );
    }

    let expected_sites: BTreeSet<(String, String)> = [
        ("atomic_load", "an acquire-release load"),
        ("atomic_load", "a release load"),
        ("atomic_store", "an acquire-release store"),
        ("atomic_store", "an acquire store"),
        (
            "atomic_compare_exchange",
            "an acquire-release failure ordering",
        ),
        ("atomic_compare_exchange", "a release failure ordering"),
        (
            "atomic_compare_exchange_weak",
            "an acquire-release failure ordering",
        ),
        ("atomic_compare_exchange_weak", "a release failure ordering"),
    ]
    .into_iter()
    .map(|(h, s)| {
        (
            format!("{PREFIX}{h}"),
            format!("there is no such thing as {s}"),
        )
    })
    .collect();
    for fam in ["access", "pointer-access", "u32"] {
        let (_, _, report) = &parsed[fam];
        let events: Vec<Vec<&str>> = report
            .lines()
            .filter(|l| l.starts_with("literal-panic\t"))
            .map(|l| l.split('\t').collect())
            .collect();
        let actual_sites: BTreeSet<(String, String)> = events
            .iter()
            .map(|e| {
                require(e.len() >= 5, "malformed literal-panic line");
                (e[1].to_string(), e[4].to_string())
            })
            .collect();
        require(
            events.len() == 8 && actual_sites == expected_sites,
            format!("static panic sites in {fam}"),
        );
    }
    println!(
        "PASS {target}: {total} integer permissions, 91 ordering entries, 25 pointer RMW edges"
    );
}

/// Strip Rust line (`//...`) and nested block (`/*...*/`) comments lexically without
/// letting comment markers inside `//` line comments or string literals swallow code.
fn strip_ghost(body: &str) -> String {
    let bytes = body.as_bytes();
    let mut clean = String::with_capacity(body.len());
    let mut i = 0;
    while i < bytes.len() {
        // Line comment: ends strictly at '\n'; never starts a block comment.
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            clean.push(' ');
            continue;
        }
        // Nested Rust block comment (including /*@ ... @*/ ghost blocks).
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let mut depth = 1usize;
            i += 2;
            while i < bytes.len() && depth > 0 {
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            require(depth == 0, "unclosed Rust block comment in witness body");
            let prev_ident = clean
                .as_bytes()
                .last()
                .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_');
            let next_ident = bytes
                .get(i)
                .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_');
            if prev_ident && next_ident {
                clean.push(' ');
            }
            continue;
        }
        // Raw string literal r"..." / r#"..."# / br#"..."#
        if bytes[i] == b'r' || (i + 1 < bytes.len() && bytes[i] == b'b' && bytes[i + 1] == b'r') {
            let start = i;
            let mut j = if bytes[i] == b'b' { i + 2 } else { i + 1 };
            let mut hashes = 0usize;
            while j < bytes.len() && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'"' {
                j += 1;
                let mut closed = false;
                while j < bytes.len() {
                    if bytes[j] == b'"' {
                        let mut k = 0;
                        while k < hashes && j + 1 + k < bytes.len() && bytes[j + 1 + k] == b'#' {
                            k += 1;
                        }
                        if k == hashes {
                            j += 1 + hashes;
                            closed = true;
                            break;
                        }
                    }
                    j += 1;
                }
                require(closed, "unclosed raw string literal in witness body");
                clean.push_str(&body[start..j]);
                i = j;
                continue;
            }
        }
        // Quoted string literal
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                } else {
                    i += 1;
                }
            }
            require(closed, "unclosed string literal in witness body");
            clean.push_str(&body[start..i]);
            continue;
        }
        let ch = body[i..].chars().next().unwrap();
        clean.push(ch);
        i += ch.len_utf8();
    }
    clean.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn replace_ident_whole(text: &str, from: &str, to: &str) -> String {
    let bytes = text.as_bytes();
    let fbytes = from.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + fbytes.len() <= bytes.len() && &bytes[i..i + fbytes.len()] == fbytes {
            let prev_ident =
                i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let next_ident = i + fbytes.len() < bytes.len()
                && (bytes[i + fbytes.len()].is_ascii_alphanumeric()
                    || bytes[i + fbytes.len()] == b'_');
            if !prev_ident && !next_ident {
                out.push_str(to);
                i += fbytes.len();
                continue;
            }
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn check_forwarding_body(sig: &str, body: &str, method: &str, ty: &str) {
    let params_str = sig
        .split_once('(')
        .and_then(|(_, r)| r.split_once(')'))
        .map(|(p, _)| p)
        .unwrap_or_else(|| fail(format!("bad witness signature {sig}")));
    let mut args = Vec::new();
    let mut seen_args = HashSet::new();
    for part in params_str.split(',') {
        let part = part.trim();
        if part.is_empty() {
            continue;
        }
        let (name, _) = part
            .split_once(':')
            .unwrap_or_else(|| fail(format!("bad witness parameter {part}")));
        let name = name.trim();
        require(is_ident(name), format!("bad witness parameter name {name}"));
        require(
            seen_args.insert(name),
            format!("duplicate witness parameter name {name}"),
        );
        args.push(name);
    }
    if method != "from_ptr" {
        require(
            !args.is_empty() && args[0] == "receiver",
            format!(
                "witness {method} first parameter must be `receiver`, found {:?}",
                args
            ),
        );
        for extra in &args[1..] {
            require(
                *extra != "self" && *extra != "receiver",
                format!("witness {method} non-receiver parameter cannot be named `{extra}`"),
            );
        }
    }
    let mut code = strip_ghost(body);
    if ty == "*mut T" {
        let operand = if method == "from_ptr" {
            "ptr".to_string()
        } else if method == "load" {
            format!("{} as *const AtomicPtr<T> as *mut *mut T", args[0])
        } else {
            format!("{} as *mut *mut T", args[1])
        };
        let shape = format!(
            "unsafe {{ crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>({operand}) }}; "
        );
        require(
            code.starts_with(&shape),
            "missing checked thin-pointer witness",
        );
        code = code[shape.len()..].to_string();
    }
    if method == "from_ptr" {
        let result = sig
            .split_once("-> &'a ")
            .map(|(_, r)| {
                r.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .next()
                    .unwrap_or("")
            })
            .unwrap_or("");
        let name = if ty == "*mut T" {
            format!("{result}::<T>")
        } else {
            result.to_string()
        };
        let ok = code == format!("let view = unsafe {{ {name}::from_ptr(ptr) }}; view")
            || code == format!("let result = unsafe {{ {name}::from_ptr(ptr) }}; result");
        require(
            args == ["ptr"] && ok,
            format!("constructor adapter changed: {code}"),
        );
    } else {
        let call = format!("receiver.{method}({})", args[1..].join(", "));
        require(
            !args.is_empty()
                && args[0] == "receiver"
                && (code == call || (method == "store" && code == format!("{call};"))),
            format!("method adapter changed: {code}"),
        );
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokKind {
    Ident,
    RawIdent,
    Lifetime,
    Literal,
    Punct(char),
    GhostLine,
    GhostBlock,
}

#[derive(Clone, Debug)]
struct LexTok {
    kind: TokKind,
    start: usize,
    end: usize,
}

impl LexTok {
    fn text<'a>(&self, src: &'a str) -> &'a str {
        &src[self.start..self.end]
    }

    fn ident_name<'a>(&self, src: &'a str) -> Option<&'a str> {
        match self.kind {
            TokKind::Ident => Some(&src[self.start..self.end]),
            TokKind::RawIdent => Some(&src[self.start + 2..self.end]),
            _ => None,
        }
    }
}

fn is_rust_whitespace(ch: char) -> bool {
    ch.is_whitespace()
        || matches!(
            ch,
            '\u{0085}' | '\u{200E}' | '\u{200F}' | '\u{2028}' | '\u{2029}'
        )
}

fn is_rust_ident_start(ch: char) -> bool {
    ch == '_' || ch.is_alphabetic()
}

fn is_rust_ident_continue(ch: char) -> bool {
    ch == '_' || ch.is_alphanumeric()
}

/// Lexical Rust tokenizer that skips ordinary `//` and nested `/* ... */` comments,
/// preserves VeriFast `//@ ...` and `/*@ ... @*/` annotations, handles Unicode
/// Pattern_White_Space and raw identifiers (`r#ident`), and respects all string/char literals.
fn lex_rust(src: &str) -> Vec<LexTok> {
    let bytes = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let ch = src[i..].chars().next().unwrap();
        if is_rust_whitespace(ch) {
            i += ch.len_utf8();
            continue;
        }
        let b = bytes[i];
        // Line comment or VeriFast `//@` ghost line.
        if i + 1 < bytes.len() && b == b'/' && bytes[i + 1] == b'/' {
            let start = i;
            let is_ghost = i + 2 < bytes.len() && bytes[i + 2] == b'@';
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            if is_ghost {
                toks.push(LexTok {
                    kind: TokKind::GhostLine,
                    start,
                    end: i,
                });
            }
            continue;
        }
        // Block comment (nested) or VeriFast `/*@ ... @*/` ghost block.
        if i + 1 < bytes.len() && b == b'/' && bytes[i + 1] == b'*' {
            let start = i;
            if i + 2 < bytes.len() && bytes[i + 2] == b'@' {
                i += 3;
                let mut closed = false;
                while i + 2 < bytes.len() {
                    if bytes[i] == b'@' && bytes[i + 1] == b'*' && bytes[i + 2] == b'/' {
                        i += 3;
                        closed = true;
                        break;
                    }
                    i += 1;
                }
                require(closed, "unclosed VeriFast /*@ ... @*/ ghost block");
                toks.push(LexTok {
                    kind: TokKind::GhostBlock,
                    start,
                    end: i,
                });
            } else {
                let mut depth = 1usize;
                i += 2;
                while i < bytes.len() && depth > 0 {
                    if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                        depth += 1;
                        i += 2;
                    } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                require(depth == 0, "unclosed Rust block comment");
            }
            continue;
        }
        // Raw string literal: r"...", r#"..."#, br#"..."#, cr#"..."#.
        if b == b'r' || ((b == b'b' || b == b'c') && i + 1 < bytes.len() && bytes[i + 1] == b'r') {
            let start = i;
            let mut j = if b == b'r' { i + 1 } else { i + 2 };
            let mut hashes = 0usize;
            while j < bytes.len() && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'"' {
                j += 1;
                let mut closed = false;
                while j < bytes.len() {
                    if bytes[j] == b'"' {
                        let mut k = 0;
                        while k < hashes && j + 1 + k < bytes.len() && bytes[j + 1 + k] == b'#' {
                            k += 1;
                        }
                        if k == hashes {
                            j += 1 + hashes;
                            closed = true;
                            break;
                        }
                    }
                    j += 1;
                }
                require(closed, "unclosed raw string literal");
                toks.push(LexTok {
                    kind: TokKind::Literal,
                    start,
                    end: j,
                });
                i = j;
                continue;
            }
        }
        // Raw identifier: r#<ident>.
        if b == b'r' && i + 2 < bytes.len() && bytes[i + 1] == b'#' {
            if let Some(id_ch) = src[i + 2..].chars().next() {
                if is_rust_ident_start(id_ch) {
                    let start = i;
                    i += 2 + id_ch.len_utf8();
                    while i < bytes.len() {
                        let c = src[i..].chars().next().unwrap();
                        if is_rust_ident_continue(c) {
                            i += c.len_utf8();
                        } else {
                            break;
                        }
                    }
                    toks.push(LexTok {
                        kind: TokKind::RawIdent,
                        start,
                        end: i,
                    });
                    continue;
                }
            }
        }
        // Byte/C string literal or byte char literal: b"...", c"...", b'...'.
        if (b == b'b' || b == b'c') && i + 1 < bytes.len() && bytes[i + 1] == b'"' {
            let start = i;
            i += 2;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                } else {
                    i += 1;
                }
            }
            require(closed, "unclosed byte/c string literal");
            toks.push(LexTok {
                kind: TokKind::Literal,
                start,
                end: i,
            });
            continue;
        }
        if b == b'b' && i + 1 < bytes.len() && bytes[i + 1] == b'\'' {
            let start = i;
            i += 2;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'\'' {
                    i += 1;
                    closed = true;
                    break;
                } else {
                    i += 1;
                }
            }
            require(closed, "unclosed byte char literal");
            toks.push(LexTok {
                kind: TokKind::Literal,
                start,
                end: i,
            });
            continue;
        }
        // Quoted string literal.
        if b == b'"' {
            let start = i;
            i += 1;
            let mut closed = false;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    closed = true;
                    break;
                } else {
                    i += 1;
                }
            }
            require(closed, "unclosed string literal");
            toks.push(LexTok {
                kind: TokKind::Literal,
                start,
                end: i,
            });
            continue;
        }
        // Char literal vs lifetime (`'a`).
        if b == b'\'' {
            let start = i;
            if i + 1 < bytes.len() && bytes[i + 1] == b'\\' {
                i += 2;
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                    } else if bytes[i] == b'\'' {
                        i += 1;
                        closed = true;
                        break;
                    } else {
                        i += 1;
                    }
                }
                require(closed, "unclosed escaped char literal");
                toks.push(LexTok {
                    kind: TokKind::Literal,
                    start,
                    end: i,
                });
                continue;
            }
            let after_quote = &src[i + 1..];
            if let Some(ch2) = after_quote.chars().next() {
                let next_idx = i + 1 + ch2.len_utf8();
                if next_idx < bytes.len() && bytes[next_idx] == b'\'' && ch2 != '\n' {
                    i = next_idx + 1;
                    toks.push(LexTok {
                        kind: TokKind::Literal,
                        start,
                        end: i,
                    });
                    continue;
                }
            }
            // Lifetime token.
            i += 1;
            while i < bytes.len() {
                let c = src[i..].chars().next().unwrap();
                if is_rust_ident_continue(c) {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            toks.push(LexTok {
                kind: TokKind::Lifetime,
                start,
                end: i,
            });
            continue;
        }
        // Identifier (ASCII or Unicode).
        if is_rust_ident_start(ch) {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c = src[i..].chars().next().unwrap();
                if is_rust_ident_continue(c) {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            toks.push(LexTok {
                kind: TokKind::Ident,
                start,
                end: i,
            });
            continue;
        }
        // Numeric literal.
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            toks.push(LexTok {
                kind: TokKind::Literal,
                start,
                end: i,
            });
            continue;
        }
        // Punctuation (single UTF-8 char).
        let start = i;
        i += ch.len_utf8();
        toks.push(LexTok {
            kind: TokKind::Punct(ch),
            start,
            end: i,
        });
    }
    toks
}

fn strip_comments_preserve_lines(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let mut depth = 1usize;
            i += 2;
            while i < bytes.len() && depth > 0 {
                if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            require(depth == 0, "unclosed block comment inside ghost block");
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn extract_ghost_decl(source: &str, decl: &str) -> String {
    let toks = lex_rust(source);
    let mut depth = 0usize;
    let mut found = Vec::new();
    for tok in &toks {
        match tok.kind {
            TokKind::Punct('{') => depth += 1,
            TokKind::Punct('}') => depth = depth.saturating_sub(1),
            TokKind::GhostBlock if depth == 0 => {
                let raw = tok.text(source);
                let inner = &raw[3..raw.len() - 3];
                let cleaned = strip_comments_preserve_lines(inner);
                let lines: Vec<&str> = cleaned.lines().collect();
                for (i, line) in lines.iter().enumerate() {
                    let trimmed = line.trim();
                    if trimmed.starts_with(&format!("fix {decl}"))
                        && trimmed[4 + decl.len()..]
                            .chars()
                            .next()
                            .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_')
                    {
                        found.push(trimmed.to_string());
                    } else if trimmed.starts_with(&format!("inductive {decl}"))
                        && trimmed[10 + decl.len()..]
                            .chars()
                            .next()
                            .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_')
                    {
                        require(
                            trimmed.ends_with(';'),
                            format!("incomplete inductive {decl}"),
                        );
                        found.push(trimmed.to_string());
                    } else if trimmed.starts_with(&format!("pred {decl}"))
                        && trimmed[5 + decl.len()..]
                            .chars()
                            .next()
                            .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_')
                    {
                        require(trimmed.ends_with(';'), format!("incomplete pred {decl}"));
                        found.push(trimmed.to_string());
                    } else if trimmed.starts_with(&format!("pred_ctor {decl}"))
                        && trimmed[10 + decl.len()..]
                            .chars()
                            .next()
                            .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_')
                    {
                        require(
                            i + 1 < lines.len() && lines[i + 1].trim_end().ends_with(';'),
                            format!("incomplete pred_ctor {decl}"),
                        );
                        found.push(format!("{}\n{}", trimmed, lines[i + 1].trim_end()));
                    }
                }
            }
            _ => {}
        }
    }
    require(
        found.len() == 1,
        format!(
            "expected 1 top-level ghost declaration of {decl}, found {}",
            found.len()
        ),
    );
    found.pop().unwrap()
}

/// Extract a unique, unattributed top-level `unsafe fn <witness>` from Rust source using the
/// full Rust lexer so ordinary comments, string literals, nested modules, and `#[cfg(...)]` items
/// can never shadow or forge a witness contract.
fn extract_fn_with_quals(
    text: &str,
    witness: &str,
    expected_quals: &[&str],
) -> (String, String, String) {
    let toks = lex_rust(text);
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;

    let mut pending_attrs: Vec<String> = Vec::new();
    let mut pending_quals: Vec<String> = Vec::new();
    let mut matches: Vec<(Vec<String>, Vec<String>, String, String, String)> = Vec::new();

    let mut idx = 0usize;
    while idx < toks.len() {
        let tok = &toks[idx];
        let at_top = brace_depth == 0 && paren_depth == 0 && bracket_depth == 0;

        // Collect top-level outer/inner attributes `#[...]` / `#![...]`.
        if at_top && tok.kind == TokKind::Punct('#') {
            let mut j = idx + 1;
            let is_inner = j < toks.len() && toks[j].kind == TokKind::Punct('!');
            if is_inner {
                j += 1;
            }
            if j < toks.len() && toks[j].kind == TokKind::Punct('[') {
                let start = tok.start;
                let mut d = 1usize;
                j += 1;
                while j < toks.len() && d > 0 {
                    match toks[j].kind {
                        TokKind::Punct('[') => d += 1,
                        TokKind::Punct(']') => d -= 1,
                        _ => {}
                    }
                    j += 1;
                }
                require(d == 0, "unclosed attribute bracket");
                if !is_inner {
                    pending_attrs.push(text[start..toks[j - 1].end].to_string());
                }
                idx = j;
                continue;
            }
        }

        // Collect top-level function qualifiers (`pub`, `pub(...)`, `unsafe`, `const`, `async`, `extern ...`).
        if at_top && tok.kind == TokKind::Ident {
            let word = tok.text(text);
            if matches!(word, "pub" | "unsafe" | "const" | "async" | "extern") {
                let mut q = word.to_string();
                let mut j = idx + 1;
                if word == "pub" && j < toks.len() && toks[j].kind == TokKind::Punct('(') {
                    let mut d = 1usize;
                    let s = toks[j].start;
                    j += 1;
                    while j < toks.len() && d > 0 {
                        match toks[j].kind {
                            TokKind::Punct('(') => d += 1,
                            TokKind::Punct(')') => d -= 1,
                            _ => {}
                        }
                        j += 1;
                    }
                    require(d == 0, "unclosed pub(...) qualifier");
                    q.push_str(&text[s..toks[j - 1].end]);
                } else if word == "extern" && j < toks.len() && toks[j].kind == TokKind::Literal {
                    q.push(' ');
                    q.push_str(toks[j].text(text));
                    j += 1;
                }
                pending_quals.push(q);
                idx = j;
                continue;
            }
        }

        // Check ANY `fn <witness>` (including `fn r#<witness>`) anywhere in the file (at any depth or visibility).
        if tok.kind == TokKind::Ident
            && tok.text(text) == "fn"
            && idx + 1 < toks.len()
            && toks[idx + 1].ident_name(text) == Some(witness)
        {
            require(
                at_top,
                format!(
                    "witness {witness} must be a top-level function (found nested at depth {brace_depth}/{paren_depth}/{bracket_depth})"
                ),
            );
            let attrs = std::mem::take(&mut pending_attrs);
            let quals = std::mem::take(&mut pending_quals);

            // Scan from right after `witness` name up to the body's opening `{`.
            let sig_start = toks[idx + 1].end;
            let mut j = idx + 2;
            let mut sig_end = sig_start;
            let mut clauses: Vec<String> = Vec::new();
            let mut saw_clause = false;
            let mut sig_paren = 0usize;
            let mut sig_bracket = 0usize;
            let mut sig_angle = 0usize;
            while j < toks.len() {
                match toks[j].kind {
                    TokKind::GhostLine => {
                        clauses.push(toks[j].text(text).to_string());
                        saw_clause = true;
                        j += 1;
                    }
                    TokKind::GhostBlock => {
                        if saw_clause {
                            fail(format!(
                                "unexpected ghost block inside contract clauses of {witness}"
                            ));
                        }
                        j += 1;
                    }
                    TokKind::Punct('{') if sig_paren == 0 && sig_bracket == 0 && sig_angle == 0 => {
                        break;
                    }
                    TokKind::Punct(';') if sig_paren == 0 && sig_bracket == 0 && sig_angle == 0 => {
                        fail(format!("witness {witness} has no body"));
                    }
                    TokKind::Punct('(') => {
                        require(
                            !saw_clause,
                            format!("unexpected tokens after ghost clauses in {witness}"),
                        );
                        sig_paren += 1;
                        sig_end = toks[j].end;
                        j += 1;
                    }
                    TokKind::Punct(')') => {
                        sig_paren = sig_paren.saturating_sub(1);
                        sig_end = toks[j].end;
                        j += 1;
                    }
                    TokKind::Punct('[') => {
                        require(
                            !saw_clause,
                            format!("unexpected tokens after ghost clauses in {witness}"),
                        );
                        sig_bracket += 1;
                        sig_end = toks[j].end;
                        j += 1;
                    }
                    TokKind::Punct(']') => {
                        sig_bracket = sig_bracket.saturating_sub(1);
                        sig_end = toks[j].end;
                        j += 1;
                    }
                    TokKind::Punct('<') => {
                        require(
                            !saw_clause,
                            format!("unexpected tokens after ghost clauses in {witness}"),
                        );
                        sig_angle += 1;
                        sig_end = toks[j].end;
                        j += 1;
                    }
                    TokKind::Punct('>') => {
                        // Do not decrement on `->` arrow.
                        let is_arrow = j > 0
                            && toks[j - 1].kind == TokKind::Punct('-')
                            && toks[j - 1].end == toks[j].start;
                        if !is_arrow {
                            sig_angle = sig_angle.saturating_sub(1);
                        }
                        sig_end = toks[j].end;
                        j += 1;
                    }
                    _ => {
                        require(
                            !saw_clause,
                            format!("unexpected tokens after ghost clauses in {witness}"),
                        );
                        sig_end = toks[j].end;
                        j += 1;
                    }
                }
            }
            require(
                j < toks.len() && toks[j].kind == TokKind::Punct('{'),
                format!("missing opening '{{' for witness {witness}"),
            );
            require(
                clauses.len() == 3
                    && clauses[0].starts_with("//@ req ")
                    && clauses[1].starts_with("//@ ens ")
                    && clauses[2].starts_with("//@ on_unwind_ens "),
                format!(
                    "unexpected witness contract clauses for {witness}: {:?}",
                    clauses
                ),
            );
            let body_start = toks[j].end;
            let mut bd = 1usize;
            j += 1;
            while j < toks.len() && bd > 0 {
                match toks[j].kind {
                    TokKind::Punct('{') => bd += 1,
                    TokKind::Punct('}') => bd -= 1,
                    _ => {}
                }
                j += 1;
            }
            require(bd == 0, format!("unclosed body for witness {witness}"));
            let body_end = toks[j - 1].start;
            let fn_sig = strip_ghost(&text[sig_start..sig_end]);
            let clauses_str = format!("{}\n{}\n{}\n", clauses[0], clauses[1], clauses[2]);
            let body_str = text[body_start..body_end].to_string();
            matches.push((attrs, quals, fn_sig, clauses_str, body_str));
            idx = j;
            continue;
        }

        // Track delimiters and reset pending attributes/qualifiers on item boundaries.
        match tok.kind {
            TokKind::Punct('{') => {
                brace_depth += 1;
                pending_attrs.clear();
                pending_quals.clear();
            }
            TokKind::Punct('}') => {
                brace_depth = brace_depth.saturating_sub(1);
                if brace_depth == 0 {
                    pending_attrs.clear();
                    pending_quals.clear();
                }
            }
            TokKind::Punct('(') => paren_depth += 1,
            TokKind::Punct(')') => paren_depth = paren_depth.saturating_sub(1),
            TokKind::Punct('[') => bracket_depth += 1,
            TokKind::Punct(']') => bracket_depth = bracket_depth.saturating_sub(1),
            TokKind::Punct(';') if at_top => {
                pending_attrs.clear();
                pending_quals.clear();
            }
            TokKind::GhostLine | TokKind::GhostBlock => {}
            _ if at_top => {
                // Any other top-level item keyword (`use`, `struct`, `macro_rules`, `mod`, `fn` of another name)
                // consumes pending qualifiers; if it's not a qualifier, clear qualifiers/attrs after skipping item.
                pending_attrs.clear();
                pending_quals.clear();
            }
            _ => {}
        }
        idx += 1;
    }

    require(
        matches.len() == 1,
        format!(
            "expected 1 top-level witness {witness}, found {}",
            matches.len()
        ),
    );
    let (attrs, quals, fn_sig, clauses, body) = matches.pop().unwrap();
    require(
        attrs.is_empty(),
        format!(
            "witness {witness} must not carry attributes (found {:?})",
            attrs
        ),
    );
    require(
        quals.len() == expected_quals.len()
            && quals.iter().zip(expected_quals.iter()).all(|(a, b)| a == b),
        format!(
            "witness {witness} must be declared with qualifiers {:?} (found {:?})",
            expected_quals, quals
        ),
    );
    (fn_sig, clauses, body)
}

fn extract_witness_fn(text: &str, witness: &str) -> (String, String, String) {
    extract_fn_with_quals(text, witness, &["unsafe"])
}

fn normalize_mir_ty(s: &str) -> String {
    let mut out = s
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .replace("core::sync::atomic::", "")
        .replace("sync::atomic::", "")
        .replace("atomic::", "")
        .replace("core::result::", "")
        .replace("result::", "");
    // Strip explicit lifetime on shared atomic references (e.g. `&'a Atomic<...>` -> `&Atomic<...>`).
    if let Some(after_amp) = out.strip_prefix("&'") {
        if let Some((_, rest)) = after_amp.split_once(' ') {
            out = format!("&{rest}");
        }
    }
    out
}

fn check_witness_generics(witness: &str, fn_sig: &str, ty: &str, method: &str) {
    let sig_toks = lex_rust(fn_sig);
    require(
        !sig_toks
            .iter()
            .any(|t| t.kind == TokKind::Ident && t.text(fn_sig) == "where"),
        format!("witness {witness} must not carry a `where` clause: {fn_sig}"),
    );
    let paren = fn_sig
        .find('(')
        .unwrap_or_else(|| fail(format!("missing '(' in witness signature {fn_sig}")));
    let gen_prefix: String = fn_sig[..paren]
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    let expected_gen = match (ty == "*mut T", method == "from_ptr") {
        (true, true) => "<'a, T>",
        (true, false) => "<T>",
        (false, true) => "<'a>",
        (false, false) => "",
    };
    require(
        gen_prefix == expected_gen,
        format!(
            "witness {witness} must have exact unconstrained generics `{expected_gen}`, found `{gen_prefix}`"
        ),
    );
}

fn verify_witness_mir(
    witness_mir_dir: &Path,
    module: &str,
    witness: &str,
    ty: &str,
    method: &str,
    expected_params: usize,
) {
    let mir_mod = module.replace("::", "-");
    let mir_path = witness_mir_dir.join(format!("core.{mir_mod}-{witness}.built.after.mir"));
    require(
        mir_path.exists(),
        format!(
            "missing compiled witness MIR {} (witness may be commented out or cfg-disabled)",
            mir_path.display()
        ),
    );
    let text = read_text(&mir_path);
    let mir_comment = format!("// MIR for `{module}::{witness}` after built");
    require(
        text.lines().any(|l| l == mir_comment),
        format!(
            "missing MIR identity `{mir_comment}` in {}",
            mir_path.display()
        ),
    );
    let header_exact = format!("fn {witness}(");
    let header_gen = format!("fn {witness}::<");
    let header = text
        .lines()
        .find(|l| l.starts_with(&header_exact) || l.starts_with(&header_gen))
        .unwrap_or_else(|| {
            fail(format!(
                "missing MIR header for {module}::{witness} in {}",
                mir_path.display()
            ))
        });
    let after_open = header
        .split_once('(')
        .map(|(_, r)| r)
        .unwrap_or_else(|| fail(format!("malformed MIR witness header: {header}")));
    let (params_part, ret_part) = after_open
        .split_once(") -> ")
        .unwrap_or_else(|| fail(format!("malformed MIR witness header: {header}")));
    let ret_ty = normalize_mir_ty(ret_part.trim().strip_suffix('{').unwrap_or(ret_part).trim());

    // Split top-level comma-separated parameters in MIR header and extract exact normalized types.
    let mut param_tys: Vec<String> = Vec::new();
    if !params_part.trim().is_empty() {
        let mut depth = 0usize;
        let mut start = 0usize;
        for (idx, ch) in params_part.char_indices() {
            match ch {
                '<' | '(' | '[' => depth += 1,
                '>' | ')' | ']' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    let item = params_part[start..idx].trim();
                    let (_, pty) = item.split_once(": ").unwrap_or_else(|| {
                        fail(format!("malformed MIR param `{item}` in {header}"))
                    });
                    param_tys.push(normalize_mir_ty(pty));
                    start = idx + 1;
                }
                _ => {}
            }
        }
        let item = params_part[start..].trim();
        if !item.is_empty() {
            let (_, pty) = item
                .split_once(": ")
                .unwrap_or_else(|| fail(format!("malformed MIR param `{item}` in {header}")));
            param_tys.push(normalize_mir_ty(pty));
        }
    }
    require(
        param_tys.len() == expected_params,
        format!(
            "{module}::{witness}: MIR parameter count {} != source parameter count {expected_params}",
            param_tys.len()
        ),
    );

    let (expected_param_tys, expected_ret_ty): (Vec<String>, String) = match method {
        "from_ptr" => (vec![format!("*mut {ty}")], format!("&Atomic<{ty}>")),
        "store" => (
            vec![format!("&Atomic<{ty}>"), ty.to_string(), "Ordering".into()],
            "()".into(),
        ),
        "load" => (
            vec![format!("&Atomic<{ty}>"), "Ordering".into()],
            ty.to_string(),
        ),
        "compare_exchange" | "compare_exchange_weak" => (
            vec![
                format!("&Atomic<{ty}>"),
                ty.to_string(),
                ty.to_string(),
                "Ordering".into(),
                "Ordering".into(),
            ],
            format!("Result<{ty}, {ty}>"),
        ),
        _ => (
            vec![format!("&Atomic<{ty}>"), ty.to_string(), "Ordering".into()],
            ty.to_string(),
        ),
    };
    require(
        param_tys == expected_param_tys,
        format!(
            "{module}::{witness}: MIR parameter types {:?} != expected {:?}",
            param_tys, expected_param_tys
        ),
    );
    require(
        ret_ty == expected_ret_ty,
        format!("{module}::{witness}: MIR return type `{ret_ty}` != expected `{expected_ret_ty}`"),
    );

    // Trace built MIR from bb0 to return verifying exact parameter & return forwarding.
    let blocks = mir_blocks(&mir_path);
    let mut initial_params: BTreeMap<String, usize> = BTreeMap::new();
    for i in 0..expected_params {
        initial_params.insert(format!("_{}", i + 1), i);
    }

    #[allow(clippy::too_many_arguments)]
    fn trace(
        blocks: &BTreeMap<String, Vec<String>>,
        block: &str,
        module: &str,
        witness: &str,
        ty: &str,
        method: &str,
        expected_params: usize,
        unwind_mode: bool,
        mut seen_target: usize,
        mut seen_shape: usize,
        mut param_origin: BTreeMap<String, usize>,
        mut result_locals: BTreeSet<String>,
        active: &mut HashSet<String>,
    ) {
        require(
            !active.contains(block),
            format!("{module}::{witness}: loop at {block}"),
        );
        let stmts = blocks
            .get(block)
            .unwrap_or_else(|| fail(format!("{module}::{witness}: missing block {block}")));
        active.insert(block.to_string());
        for line in stmts {
            if line.starts_with("FakeRead(")
                || line.starts_with("AscribeUserType(")
                || line.starts_with("PlaceMention(")
                || line.starts_with("Retag(")
                || line == "nop;"
            {
                continue;
            }
            if let Some((lhs, rhs)) = line.strip_suffix(';').and_then(|s| s.split_once(" = ")) {
                if let Some((call_part, ret_bb, unw_bb)) = split_call_terminator(rhs) {
                    require(
                        is_local(lhs),
                        format!("{module}::{witness}/{block}: non-local call dst {lhs}"),
                    );
                    require(
                        is_bb(ret_bb),
                        format!("{module}::{witness}/{block}: bad return bb {ret_bb}"),
                    );
                    let (raw_callee, operands) = split_call_callee_operands(call_part)
                        .unwrap_or_else(|| {
                            fail(format!("{module}::{witness}/{block}: bad call {line}"))
                        });
                    let callee_base = extract_mir_callee_base(raw_callee);
                    let expected_target = format!("Atomic::<{ty}>::{method}");
                    let is_exact_target = raw_callee == expected_target
                        || raw_callee.starts_with(&format!("{expected_target}::<"));
                    if callee_base == "ch7_pointer_shape" && ty == "*mut T" {
                        require(
                            raw_callee.ends_with("ch7_pointer_shape::<T, *mut T, ()>"),
                            format!(
                                "{module}::{witness}: ch7_pointer_shape must instantiate <T, *mut T, ()>, got {raw_callee}"
                            ),
                        );
                        require(
                            !unwind_mode,
                            format!("{module}::{witness}: ch7_pointer_shape on unwind path"),
                        );
                        require(
                            seen_shape == 0,
                            format!("{module}::{witness}: duplicate ch7_pointer_shape call"),
                        );
                        seen_shape += 1;
                        param_origin.remove(lhs);
                        result_locals.remove(lhs);
                    } else if is_exact_target {
                        require(
                            !unwind_mode,
                            format!("{module}::{witness}: target {method} on unwind path"),
                        );
                        require(
                            seen_target == 0,
                            format!("{module}::{witness}: duplicate target {method} call"),
                        );
                        let args: Vec<&str> = if operands.is_empty() {
                            Vec::new()
                        } else {
                            operands.split(", ").collect()
                        };
                        require(
                            args.len() == expected_params,
                            format!(
                                "{module}::{witness}: target {method} got {} args, expected {expected_params}",
                                args.len()
                            ),
                        );
                        for (idx, op) in args.iter().enumerate() {
                            let origin = strip_move_or_copy(op)
                                .filter(|s| is_local(s))
                                .and_then(|loc| param_origin.get(loc).copied());
                            require(
                                origin == Some(idx),
                                format!(
                                    "{module}::{witness}: argument #{idx} ({op}) to {method} is not unmodified parameter _{}",
                                    idx + 1
                                ),
                            );
                        }
                        seen_target += 1;
                        param_origin.remove(lhs);
                        result_locals.clear();
                        result_locals.insert(lhs.to_string());
                    } else {
                        fail(format!(
                            "{module}::{witness}/{block}: unexpected MIR call {raw_callee}"
                        ));
                    }
                    trace(
                        blocks,
                        ret_bb,
                        module,
                        witness,
                        ty,
                        method,
                        expected_params,
                        unwind_mode,
                        seen_target,
                        seen_shape,
                        param_origin.clone(),
                        result_locals.clone(),
                        active,
                    );
                    if let Some(ubb) = unw_bb {
                        require(
                            is_bb(ubb),
                            format!("{module}::{witness}/{block}: bad unwind bb {ubb}"),
                        );
                        trace(
                            blocks,
                            ubb,
                            module,
                            witness,
                            ty,
                            method,
                            expected_params,
                            true,
                            seen_target,
                            seen_shape,
                            param_origin,
                            result_locals,
                            active,
                        );
                    }
                    active.remove(block);
                    return;
                }
                if rhs.contains("&mut ") || rhs.contains("&raw mut ") {
                    for loc in extract_local_refs(rhs) {
                        param_origin.remove(loc);
                        result_locals.remove(loc);
                    }
                }
                if is_local(lhs) {
                    if let Some(src) = strip_move_or_copy(rhs).filter(|s| is_local(s)) {
                        if let Some(&orig) = param_origin.get(src) {
                            param_origin.insert(lhs.to_string(), orig);
                        } else {
                            param_origin.remove(lhs);
                        }
                        if result_locals.contains(src) {
                            result_locals.insert(lhs.to_string());
                        } else {
                            result_locals.remove(lhs);
                        }
                    } else if let Some(inner) =
                        rhs.strip_prefix("&(*").and_then(|s| s.strip_suffix(')'))
                    {
                        if is_local(inner) {
                            if let Some(&orig) = param_origin.get(inner) {
                                param_origin.insert(lhs.to_string(), orig);
                            } else {
                                param_origin.remove(lhs);
                            }
                            if result_locals.contains(inner) {
                                result_locals.insert(lhs.to_string());
                            } else {
                                result_locals.remove(lhs);
                            }
                        } else {
                            param_origin.remove(lhs);
                            result_locals.remove(lhs);
                        }
                    } else {
                        param_origin.remove(lhs);
                        result_locals.remove(lhs);
                    }
                } else {
                    for loc in extract_local_refs(lhs) {
                        param_origin.remove(loc);
                        result_locals.remove(loc);
                    }
                }
                continue;
            }
            if let Some(next) = parse_goto_or_false_edge(line) {
                trace(
                    blocks,
                    next,
                    module,
                    witness,
                    ty,
                    method,
                    expected_params,
                    unwind_mode,
                    seen_target,
                    seen_shape,
                    param_origin,
                    result_locals,
                    active,
                );
                active.remove(block);
                return;
            }
            if line == "return;" {
                require(
                    !unwind_mode,
                    format!("{module}::{witness}/{block}: unwind path returned normally"),
                );
                require(
                    seen_target == 1,
                    format!("{module}::{witness}: expected 1 call to {method}, saw {seen_target}"),
                );
                let need_shape = usize::from(ty == "*mut T");
                require(
                    seen_shape == need_shape,
                    format!(
                        "{module}::{witness}: expected {need_shape} ch7_pointer_shape calls, saw {seen_shape}"
                    ),
                );
                if method != "store" {
                    require(
                        result_locals.contains("_0"),
                        format!(
                            "{module}::{witness}: return value _0 is not the unmodified result of {method}"
                        ),
                    );
                }
                active.remove(block);
                return;
            }
            if line == "resume;" {
                require(
                    unwind_mode,
                    format!("{module}::{witness}/{block}: normal path reached resume"),
                );
                active.remove(block);
                return;
            }
            fail(format!(
                "{module}::{witness}/{block}: unsupported witness MIR statement {line}"
            ));
        }
        fail(format!("{module}::{witness}/{block}: missing terminator"));
    }

    let mut active = HashSet::new();
    trace(
        &blocks,
        "bb0",
        module,
        witness,
        ty,
        method,
        expected_params,
        false,
        0,
        0,
        initial_params,
        BTreeSet::new(),
        &mut active,
    );
}

fn verify_pointer_shape_empty(pointer_shape: &Path, witness_mir_dir: &Path) {
    // 1. Source check: unique unattributed `pub(crate) unsafe fn ch7_pointer_shape` with empty non-ghost body.
    let src = read_text(pointer_shape);
    let (_sig, _clauses, body) =
        extract_fn_with_quals(&src, "ch7_pointer_shape", &["pub(crate)", "unsafe"]);
    require(
        strip_ghost(&body).is_empty(),
        format!(
            "ch7_pointer_shape must have an empty source body, found `{}`",
            strip_ghost(&body)
        ),
    );

    // 2. Compiled MIR check: `intrinsics::ch7_pointer_shape` must construct `()` and return immediately.
    let mir_path = witness_mir_dir.join("core.intrinsics-ch7_pointer_shape.built.after.mir");
    require(
        mir_path.exists(),
        format!(
            "missing compiled ch7_pointer_shape MIR {}",
            mir_path.display()
        ),
    );
    let text = read_text(&mir_path);
    require(
        text.lines()
            .any(|l| l == "// MIR for `intrinsics::ch7_pointer_shape` after built"),
        format!(
            "missing MIR identity for intrinsics::ch7_pointer_shape in {}",
            mir_path.display()
        ),
    );
    let blocks = mir_blocks(&mir_path);
    require(
        blocks.len() == 1,
        format!(
            "ch7_pointer_shape MIR must have exactly 1 basic block, found {}",
            blocks.len()
        ),
    );
    let bb0 = blocks
        .get("bb0")
        .unwrap_or_else(|| fail("ch7_pointer_shape MIR missing bb0"));
    let meaningful: Vec<&str> = bb0
        .iter()
        .map(String::as_str)
        .filter(|l| !l.starts_with("FakeRead(") && !l.starts_with("PlaceMention(") && *l != "nop;")
        .collect();
    require(
        meaningful == ["_0 = const ();", "return;"],
        format!(
            "ch7_pointer_shape MIR must only return (), found {:?}",
            meaningful
        ),
    );
}

fn verify_ro_helper_mir(
    mir_path: &Path,
    expected_comment: &str,
    fn_name: &str,
    ty: &str,
    method: &str,
    is_prod: bool,
) {
    require(
        mir_path.exists(),
        format!("missing compiled MIR {}", mir_path.display()),
    );
    let text = read_text(mir_path);
    if is_prod {
        let sig_suffix = if method == "store" {
            format!(">::store(_1: &Atomic<{ty}>, _2: {ty}, _3: atomic::Ordering) -> () {{")
        } else {
            format!(
                ">::{method}(_1: &Atomic<{ty}>, _2: {ty}, _3: {ty}, _4: atomic::Ordering, _5: atomic::Ordering) -> result::Result<{ty}, {ty}> {{"
            )
        };
        require(
            text.lines()
                .any(|l| l.starts_with("fn atomic::<impl at ") && l.ends_with(&sig_suffix)),
            format!(
                "missing production MIR signature ending `{sig_suffix}` in {}",
                mir_path.display()
            ),
        );
    } else {
        require(
            text.lines().any(|l| l == expected_comment),
            format!(
                "missing MIR identity `{expected_comment}` in {}",
                mir_path.display()
            ),
        );
    }
    let blocks = mir_blocks(mir_path);

    if ty == "bool" && matches!(method, "compare_exchange" | "compare_exchange_weak") {
        if is_prod {
            for outcome in ["Ok", "Err"] {
                for old in [0u8, 1u8] {
                    trace_bool_cas(&blocks, method, outcome, old);
                }
            }
            return;
        }
        // Trace witness ro_bool_compare_exchange(_weak): identical to trace_bool_cas, using Atomic::<bool>::as_ptr -> cast::<u8>.
        for outcome in ["Ok", "Err"] {
            for old in [0u8, 1u8] {
                let mut values: HashMap<String, BoolVal> = HashMap::from([
                    ("_1".into(), BoolVal::Str("receiver")),
                    ("_2".into(), BoolVal::Str("expected")),
                    ("_3".into(), BoolVal::Str("replacement")),
                    ("_4".into(), BoolVal::Str("success")),
                    ("_5".into(), BoolVal::Str("failure")),
                ]);
                let mut block = "bb0".to_string();
                let mut visited = HashSet::new();
                let mut calls: Vec<String> = Vec::new();
                while visited.insert(block.clone()) {
                    let stmts = blocks
                        .get(&block)
                        .unwrap_or_else(|| fail(format!("{fn_name}: missing block {block}")));
                    let mut next_block: Option<String> = None;
                    for (index, line) in stmts.iter().enumerate() {
                        let last = index + 1 == stmts.len();
                        if line.starts_with("FakeRead(")
                            || line.starts_with("AscribeUserType(")
                            || line == "nop;"
                        {
                            continue;
                        }
                        if let Some((dst, rhs)) =
                            line.strip_suffix(';').and_then(|s| s.split_once(" = "))
                        {
                            if is_local(dst) {
                                if rhs == "const ()" {
                                    values.insert(dst.into(), BoolVal::Str("unit"));
                                } else if rhs == "&(*_1)" {
                                    values.insert(dst.into(), BoolVal::Str("receiver"));
                                } else if let Some(src) =
                                    strip_move_or_copy(rhs).filter(|s| is_local(s))
                                {
                                    let v = values.get(src).cloned().unwrap_or_else(|| {
                                        fail(format!("{fn_name}: missing {src}"))
                                    });
                                    values.insert(dst.into(), v);
                                } else if let Some(src) = rhs
                                    .strip_prefix("move ")
                                    .and_then(|s| s.strip_suffix(" as u8 (IntToInt)"))
                                    .filter(|s| is_local(s))
                                {
                                    match values.get(src) {
                                        Some(BoolVal::Str("expected")) => {
                                            values.insert(dst.into(), BoolVal::Byte("expected"));
                                        }
                                        Some(BoolVal::Str("replacement")) => {
                                            values.insert(dst.into(), BoolVal::Byte("replacement"));
                                        }
                                        _ => fail(format!(
                                            "{fn_name}: cast did not consume original bool operand"
                                        )),
                                    }
                                } else if let Some(src) = rhs
                                    .strip_prefix("discriminant(")
                                    .and_then(|s| s.strip_suffix(')'))
                                    .filter(|s| is_local(s))
                                {
                                    require(
                                        values.get(src)
                                            == Some(&BoolVal::Helper(outcome.into(), old)),
                                        format!(
                                            "{fn_name}: discriminator did not come from helper"
                                        ),
                                    );
                                    values.insert(
                                        dst.into(),
                                        BoolVal::U8(if outcome == "Ok" { 0 } else { 1 }),
                                    );
                                } else if let Some(inner) = rhs
                                    .strip_prefix("copy ((")
                                    .and_then(|s| s.strip_suffix(").0: u8)"))
                                {
                                    let (loc, tag) =
                                        inner.split_once(" as ").unwrap_or_else(|| {
                                            fail(format!(
                                                "{fn_name}/{block}: bad projection {line}"
                                            ))
                                        });
                                    require(
                                        is_local(loc)
                                            && (tag == "Ok" || tag == "Err")
                                            && outcome == tag
                                            && values.get(loc)
                                                == Some(&BoolVal::Helper(tag.into(), old)),
                                        format!("{fn_name}: wrong byte result projection"),
                                    );
                                    values.insert(dst.into(), BoolVal::U8(old));
                                } else if let Some(src) = rhs
                                    .strip_prefix("Ne(move ")
                                    .and_then(|s| s.strip_suffix(", const 0_u8)"))
                                    .filter(|s| is_local(s))
                                {
                                    require(
                                        values.get(src) == Some(&BoolVal::U8(old)),
                                        format!(
                                            "{fn_name}: boolean return does not use observed byte"
                                        ),
                                    );
                                    values.insert(dst.into(), BoolVal::Bool(old != 0));
                                } else if let Some(rest) =
                                    rhs.strip_prefix("result::Result::<bool, bool>::")
                                {
                                    let (tag, loc) = rest
                                        .split_once("(move ")
                                        .and_then(|(t, r)| r.strip_suffix(')').map(|l| (t, l)))
                                        .unwrap_or_else(|| {
                                            fail(format!("{fn_name}/{block}: bad Result {line}"))
                                        });
                                    require(
                                        (tag == "Ok" || tag == "Err") && is_local(loc),
                                        format!("{fn_name}/{block}: bad Result {line}"),
                                    );
                                    let b = match values.get(loc) {
                                        Some(BoolVal::Bool(b)) => *b,
                                        _ => fail(format!(
                                            "{fn_name}: public result must contain bool"
                                        )),
                                    };
                                    values.insert(dst.into(), BoolVal::Public(tag.into(), b));
                                } else if let Some((call_part, term_part)) =
                                    rhs.split_once(") -> [return: ")
                                {
                                    let (normal, unwind) = term_part
                                        .strip_suffix(']')
                                        .and_then(|s| s.split_once(", unwind: "))
                                        .unwrap_or_else(|| {
                                            fail(format!("{fn_name}/{block}: bad call {line}"))
                                        });
                                    require(
                                        is_bb(normal) && is_bb(unwind),
                                        format!("{fn_name}/{block}: bad call {line}"),
                                    );
                                    let (callee, operands) =
                                        call_part.split_once('(').unwrap_or_else(|| {
                                            fail(format!("{fn_name}/{block}: bad call {line}"))
                                        });
                                    let mut args = Vec::new();
                                    for operand in operands.split(", ") {
                                        let loc = operand
                                            .strip_prefix("move ")
                                            .filter(|s| is_local(s))
                                            .unwrap_or_else(|| {
                                                fail(format!(
                                                    "{fn_name}: unexpected {callee} arg {operand}"
                                                ))
                                            });
                                        args.push(values.get(loc).cloned().unwrap_or_else(|| {
                                            fail(format!("{fn_name}: missing {loc}"))
                                        }));
                                    }
                                    require(
                                        last && blocks
                                            .get(unwind)
                                            .is_some_and(|b| b.as_slice() == ["resume;"]),
                                        format!("{fn_name}/{callee}: extra cleanup access"),
                                    );
                                    if callee == "Atomic::<bool>::as_ptr" {
                                        require(
                                            args == [BoolVal::Str("receiver")],
                                            format!("{fn_name}: wrong as_ptr receiver"),
                                        );
                                        values.insert(dst.into(), BoolVal::Str("raw-receiver"));
                                    } else if callee == "ptr::mut_ptr::<impl *mut bool>::cast::<u8>"
                                    {
                                        require(
                                            args == [BoolVal::Str("raw-receiver")],
                                            format!("{fn_name}: cast changed slot"),
                                        );
                                        values.insert(dst.into(), BoolVal::Str("byte-slot"));
                                    } else {
                                        let expected_callee = format!("atomic_{method}::<u8>");
                                        let expected_args = vec![
                                            BoolVal::Str("byte-slot"),
                                            BoolVal::Byte("expected"),
                                            BoolVal::Byte("replacement"),
                                            BoolVal::Str("success"),
                                            BoolVal::Str("failure"),
                                        ];
                                        require(
                                            callee == expected_callee && args == expected_args,
                                            format!(
                                                "{fn_name}: wrong CAS helper/args ({callee}, {:?})",
                                                args
                                            ),
                                        );
                                        values.insert(
                                            dst.into(),
                                            BoolVal::Helper(outcome.into(), old),
                                        );
                                    }
                                    calls.push(callee.to_string());
                                    next_block = Some(normal.to_string());
                                    break;
                                } else {
                                    fail(format!(
                                        "{fn_name}/{block}: unsupported assignment {line}"
                                    ));
                                }
                                require(!last, format!("{fn_name}: block lacks terminator"));
                                continue;
                            }
                        }
                        if let Some(bb) = line
                            .strip_prefix("goto -> ")
                            .and_then(|s| s.strip_suffix(';'))
                        {
                            require(last && is_bb(bb), "nonterminal goto");
                            next_block = Some(bb.to_string());
                            break;
                        } else if let Some(rest) = line
                            .strip_prefix("switchInt(move ")
                            .and_then(|s| s.strip_suffix("];"))
                        {
                            let (loc, branches) = rest.split_once(") -> [").unwrap_or_else(|| {
                                fail(format!("{fn_name}/{block}: bad switchInt {line}"))
                            });
                            require(last && is_local(loc), "nonterminal switch");
                            let key = match values.get(loc) {
                                Some(BoolVal::U8(n)) => n.to_string(),
                                _ => fail(format!("{fn_name}/{block}: non-u8 switch value {loc}")),
                            };
                            let tgt = parse_switch_targets(branches)
                                .into_iter()
                                .find(|(k, _)| k == &key)
                                .map(|(_, v)| v)
                                .unwrap_or_else(|| {
                                    fail(format!("{fn_name}/{block}: missing switch target {key}"))
                                });
                            next_block = Some(tgt);
                            break;
                        } else if let Some(real) = line
                            .strip_prefix("falseEdge -> [real: ")
                            .and_then(|s| s.strip_suffix("];"))
                            .and_then(|s| s.split_once(", imaginary: "))
                            .filter(|(r, i)| is_bb(r) && is_bb(i))
                            .map(|(r, _)| r)
                        {
                            require(last, "nonterminal falseEdge");
                            next_block = Some(real.to_string());
                            break;
                        } else if let Some(loc) = line
                            .strip_prefix("PlaceMention(")
                            .and_then(|s| s.strip_suffix(");"))
                            .filter(|s| is_local(s))
                        {
                            require(
                                !last
                                    && values.get(loc)
                                        == Some(&BoolVal::Helper(outcome.into(), old)),
                                "unexpected place mention",
                            );
                        } else if line == "return;" {
                            require(
                                last && values.get("_0")
                                    == Some(&BoolVal::Public(outcome.into(), old != 0)),
                                format!("{fn_name}: incorrect public return"),
                            );
                            let expected_calls = vec![
                                "Atomic::<bool>::as_ptr".to_string(),
                                "ptr::mut_ptr::<impl *mut bool>::cast::<u8>".to_string(),
                                format!("atomic_{method}::<u8>"),
                            ];
                            require(
                                calls == expected_calls,
                                format!("{fn_name}: wrong calls {:?}", calls),
                            );
                            next_block = None;
                            break;
                        } else {
                            fail(format!("{fn_name}/{block}: unsupported operation {line}"));
                        }
                    }
                    if let Some(nb) = next_block {
                        block = nb;
                    } else {
                        break;
                    }
                }
            }
        }
        return;
    }

    // Straight-line helper wrapper tracer for:
    // - Atomic<bool>::store / ro_bool_store
    // - Atomic<integer>::{store, compare_exchange, compare_exchange_weak} / ro_<int>_*
    // - Atomic<*mut T>::{store, compare_exchange, compare_exchange_weak} / ro_ptr_*
    let mut values: HashMap<String, &str> = HashMap::from([("_1".into(), "receiver")]);
    if method == "store" {
        values.insert("_2".into(), "val");
        values.insert("_3".into(), "order");
    } else {
        values.insert("_2".into(), "current");
        values.insert("_3".into(), "new");
        values.insert("_4".into(), "success");
        values.insert("_5".into(), "failure");
    }
    let mut block = "bb0".to_string();
    let mut visited = HashSet::new();
    let mut calls: Vec<String> = Vec::new();
    while visited.insert(block.clone()) {
        let stmts = blocks
            .get(&block)
            .unwrap_or_else(|| fail(format!("{fn_name}: missing block {block}")));
        let mut next_block: Option<String> = None;
        for (index, line) in stmts.iter().enumerate() {
            let last = index + 1 == stmts.len();
            if line.starts_with("FakeRead(")
                || line.starts_with("AscribeUserType(")
                || line == "nop;"
            {
                continue;
            }
            if let Some((dst, rhs)) = line.strip_suffix(';').and_then(|s| s.split_once(" = ")) {
                if is_local(dst) {
                    if rhs == "const ()" {
                        values.insert(dst.into(), "unit");
                    } else if rhs == "&(*_1)" {
                        values.insert(dst.into(), "receiver");
                    } else if rhs
                        == "&((*_1).0: cell::UnsafeCell<sync::atomic::private::Align1<u8>>)"
                        && ty == "bool"
                        && is_prod
                    {
                        values.insert(dst.into(), "receiver-cell");
                    } else if let Some(src) = strip_move_or_copy(rhs).filter(|s| is_local(s)) {
                        let v = *values
                            .get(src)
                            .unwrap_or_else(|| fail(format!("{fn_name}: missing {src}")));
                        values.insert(dst.into(), v);
                    } else if let Some(src) = rhs
                        .strip_prefix("move ")
                        .and_then(|s| s.strip_suffix(" as u8 (IntToInt)"))
                        .filter(|s| is_local(s))
                    {
                        require(
                            ty == "bool" && values.get(src) == Some(&"val"),
                            format!("{fn_name}: unexpected bool->u8 cast of {src}"),
                        );
                        values.insert(dst.into(), "val-byte");
                    } else if let Some(src) = rhs
                        .strip_suffix(" as *mut *mut T (PtrToPtr)")
                        .and_then(strip_move_or_copy)
                        .filter(|s| is_local(s))
                    {
                        let expected_src = if method == "store" { "val" } else { "current" };
                        require(
                            ty == "*mut T" && !is_prod && values.get(src) == Some(&expected_src),
                            format!("{fn_name}: unexpected pointer shape cast of {src}"),
                        );
                        values.insert(dst.into(), "shape-arg");
                    } else if let Some((call_part, term_part)) = rhs.split_once(") -> [return: ") {
                        let (normal, unwind) = term_part
                            .strip_suffix(']')
                            .and_then(|s| s.split_once(", unwind: "))
                            .unwrap_or_else(|| fail(format!("{fn_name}/{block}: bad call {line}")));
                        require(
                            is_bb(normal) && is_bb(unwind),
                            format!("{fn_name}/{block}: bad call {line}"),
                        );
                        require(
                            last && blocks
                                .get(unwind)
                                .is_some_and(|b| b.as_slice() == ["resume;"]),
                            format!("{fn_name}: extra cleanup access"),
                        );
                        let (callee, operands) = split_call_callee_operands(call_part)
                            .unwrap_or_else(|| fail(format!("{fn_name}/{block}: bad call {line}")));
                        let mut args: Vec<&str> = Vec::new();
                        for operand in operands.split(", ") {
                            let loc = strip_move_or_copy(operand)
                                .filter(|s| is_local(s))
                                .unwrap_or_else(|| {
                                    fail(format!("{fn_name}: unexpected {callee} arg {operand}"))
                                });
                            args.push(
                                *values
                                    .get(loc)
                                    .unwrap_or_else(|| fail(format!("{fn_name}: missing {loc}"))),
                            );
                        }
                        let norm_callee = callee.strip_prefix("atomic::").unwrap_or(callee);
                        let expected_as_ptr = format!("Atomic::<{ty}>::as_ptr");
                        if ty == "bool" && is_prod && callee == "UnsafeCell::<Align1<u8>>::get" {
                            require(
                                args == ["receiver-cell"],
                                format!("{fn_name}: wrong cell receiver"),
                            );
                            values.insert(dst.into(), "raw-receiver");
                        } else if ty == "bool"
                            && is_prod
                            && callee == "ptr::mut_ptr::<impl *mut Align1<u8>>::cast::<u8>"
                        {
                            require(
                                args == ["raw-receiver"],
                                format!("{fn_name}: cast changed slot"),
                            );
                            values.insert(dst.into(), "slot");
                        } else if ty == "bool" && !is_prod && callee == "Atomic::<bool>::as_ptr" {
                            require(
                                args == ["receiver"],
                                format!("{fn_name}: wrong as_ptr receiver"),
                            );
                            values.insert(dst.into(), "raw-receiver");
                        } else if ty == "bool"
                            && !is_prod
                            && callee == "ptr::mut_ptr::<impl *mut bool>::cast::<u8>"
                        {
                            require(
                                args == ["raw-receiver"],
                                format!("{fn_name}: cast changed slot"),
                            );
                            values.insert(dst.into(), "slot");
                        } else if ty == "*mut T"
                            && !is_prod
                            && norm_callee.ends_with("ch7_pointer_shape::<T, *mut T, ()>")
                        {
                            require(
                                args == ["shape-arg"],
                                format!("{fn_name}: wrong ch7_pointer_shape arg"),
                            );
                            values.insert(dst.into(), "shape-unit");
                            calls.push("ch7_pointer_shape::<T, *mut T, ()>".to_string());
                            next_block = Some(normal.to_string());
                            break;
                        } else if ty != "bool" && callee == expected_as_ptr {
                            require(
                                args == ["receiver"],
                                format!("{fn_name}: wrong as_ptr receiver"),
                            );
                            values.insert(dst.into(), "slot");
                        } else if method == "store" {
                            let exp_callee = if ty == "bool" {
                                "atomic_store::<u8, false>".to_string()
                            } else {
                                format!("atomic_store::<{ty}, false>")
                            };
                            let exp_args = if ty == "bool" {
                                vec!["slot", "val-byte", "order"]
                            } else {
                                vec!["slot", "val", "order"]
                            };
                            require(
                                norm_callee == exp_callee && args == exp_args,
                                format!(
                                    "{fn_name}: wrong store helper/args ({norm_callee}, {:?})",
                                    args
                                ),
                            );
                            values.insert(dst.into(), "helper-unit");
                        } else {
                            let exp_callee = format!("atomic_{method}::<{ty}>");
                            let exp_args = vec!["slot", "current", "new", "success", "failure"];
                            require(
                                norm_callee == exp_callee && args == exp_args,
                                format!(
                                    "{fn_name}: wrong CAS helper/args ({norm_callee}, {:?})",
                                    args
                                ),
                            );
                            values.insert(dst.into(), "helper-ret");
                        }
                        calls.push(norm_callee.to_string());
                        next_block = Some(normal.to_string());
                        break;
                    } else {
                        fail(format!("{fn_name}/{block}: unsupported assignment {line}"));
                    }
                    require(!last, format!("{fn_name}: block lacks terminator"));
                    continue;
                }
            }
            if line == "return;" {
                require(last, "nonterminal return");
                let expected_calls: Vec<String> = match (ty, is_prod, method) {
                    ("bool", true, "store") => vec![
                        "UnsafeCell::<Align1<u8>>::get".into(),
                        "ptr::mut_ptr::<impl *mut Align1<u8>>::cast::<u8>".into(),
                        "atomic_store::<u8, false>".into(),
                    ],
                    ("bool", false, "store") => vec![
                        "Atomic::<bool>::as_ptr".into(),
                        "ptr::mut_ptr::<impl *mut bool>::cast::<u8>".into(),
                        "atomic_store::<u8, false>".into(),
                    ],
                    ("*mut T", false, "store") => vec![
                        "ch7_pointer_shape::<T, *mut T, ()>".into(),
                        "Atomic::<*mut T>::as_ptr".into(),
                        "atomic_store::<*mut T, false>".into(),
                    ],
                    ("*mut T", false, m) => vec![
                        "ch7_pointer_shape::<T, *mut T, ()>".into(),
                        "Atomic::<*mut T>::as_ptr".into(),
                        format!("atomic_{m}::<*mut T>"),
                    ],
                    (t, _, "store") => vec![
                        format!("Atomic::<{t}>::as_ptr"),
                        format!("atomic_store::<{t}, false>"),
                    ],
                    (t, _, m) => vec![
                        format!("Atomic::<{t}>::as_ptr"),
                        format!("atomic_{m}::<{t}>"),
                    ],
                };
                require(
                    calls == expected_calls,
                    format!("{fn_name}: wrong call sequence {:?}", calls),
                );
                if method == "store" {
                    require(
                        values.get("_0") == Some(&"unit"),
                        format!("{fn_name}: store must return ()"),
                    );
                } else {
                    require(
                        values.get("_0") == Some(&"helper-ret"),
                        format!("{fn_name}: CAS must return unmodified helper result"),
                    );
                }
                return;
            }
            fail(format!("{fn_name}/{block}: unsupported operation {line}"));
        }
        block =
            next_block.unwrap_or_else(|| fail(format!("{fn_name}/{block}: missing terminator")));
    }
    fail(format!("{fn_name}: loop before return"));
}

fn check_ro_helper_source_body(ty: &str, method: &str, body: &str) {
    let code = strip_ghost(body);
    let expected = match (ty, method) {
        ("bool", "store") => {
            "unsafe { atomic_store::<_, false>(receiver.as_ptr().cast::<u8>(), val as u8, order); }"
        }
        ("bool", "compare_exchange") => {
            "let raw = unsafe { atomic_compare_exchange(receiver.as_ptr().cast::<u8>(), current as u8, new as u8, success, failure) }; match raw { Ok(x) => Ok(x != 0), Err(x) => Err(x != 0), }"
        }
        ("bool", "compare_exchange_weak") => {
            "let raw = unsafe { atomic_compare_exchange_weak(receiver.as_ptr().cast::<u8>(), current as u8, new as u8, success, failure) }; match raw { Ok(x) => Ok(x != 0), Err(x) => Err(x != 0), }"
        }
        ("*mut T", "store") => {
            "unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(val as *mut *mut T) }; unsafe { atomic_store::<_, false>(receiver.as_ptr(), val, order); }"
        }
        ("*mut T", "compare_exchange") => {
            "unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) }; let out = unsafe { atomic_compare_exchange(receiver.as_ptr(), current, new, success, failure) }; out"
        }
        ("*mut T", "compare_exchange_weak") => {
            "unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) }; let out = unsafe { atomic_compare_exchange_weak(receiver.as_ptr(), current, new, success, failure) }; out"
        }
        (
            "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" | "isize" | "usize"
            | "i128" | "u128",
            "store",
        ) => "unsafe { atomic_store::<_, false>(receiver.as_ptr(), val, order); }",
        (
            "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" | "isize" | "usize"
            | "i128" | "u128",
            "compare_exchange",
        ) => {
            "let out = unsafe { atomic_compare_exchange(receiver.as_ptr(), current, new, success, failure) }; out"
        }
        (
            "i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64" | "isize" | "usize"
            | "i128" | "u128",
            "compare_exchange_weak",
        ) => {
            "let out = unsafe { atomic_compare_exchange_weak(receiver.as_ptr(), current, new, success, failure) }; out"
        }
        _ => fail(format!(
            "unsupported readonly helper bridge ({ty}, {method})"
        )),
    };
    require(
        code == expected,
        format!(
            "readonly helper witness body ({ty}::{method}) changed:\n  got:      {code}\n  expected: {expected}"
        ),
    );
}

fn cmd_thread_spec(
    family: &str,
    src_dir: &Path,
    owners_file: &Path,
    scope_file: &Path,
    pointer_shape: &Path,
    witness_mir_dir: &Path,
    prod_mir_dir: Option<&Path>,
) {
    let owners = parse_owners(owners_file);
    let mut declarations: Vec<&str> = Vec::new();
    // (ty, module, witness, method, direct_public)
    let mut functions: Vec<(&str, &str, String, String, bool)> = Vec::new();
    match family {
        "access" => {
            for w in ["8", "16"] {
                let ty = if w == "8" { "u8" } else { "u16" };
                for m in ["view", "load", "store"] {
                    let meth = if m == "view" { "from_ptr" } else { m };
                    functions.push((
                        ty,
                        "ch7_width",
                        format!("borrowed_{m}{w}"),
                        meth.into(),
                        true,
                    ));
                }
            }
            for m in ["view", "load", "store"] {
                let meth = if m == "view" { "from_ptr" } else { m };
                functions.push((
                    "bool",
                    "ch7_bool",
                    format!("shared_bool_{m}"),
                    meth.into(),
                    true,
                ));
            }
            declarations.extend([
                "accepts_unsigned",
                "unsigned_content",
                "valid_bool_byte",
                "bool_slot_content",
            ]);
        }
        "rmw" => {
            for m in ["nand", "and"] {
                functions.push((
                    "bool",
                    "ch7_bool",
                    format!("shared_bool_{m}"),
                    format!("fetch_{m}"),
                    true,
                ));
            }
        }
        "u32" => {
            for m in [
                "from_ptr",
                "load",
                "store",
                "swap",
                "compare_exchange",
                "compare_exchange_weak",
                "fetch_add",
                "fetch_sub",
            ] {
                functions.push(("u32", "ch7_public", format!("borrowed_{m}"), m.into(), true));
            }
            declarations.extend(["accepts_word", "U32_atomic_content"]);
        }
        "pointer-access" => {
            verify_pointer_shape_empty(pointer_shape, witness_mir_dir);
            for m in ["view", "swap", "compare_exchange", "compare_exchange_weak"] {
                let meth = if m == "view" { "from_ptr" } else { m };
                functions.push((
                    "*mut T",
                    "ch7_pointer",
                    format!("thread_pointer_{m}"),
                    meth.into(),
                    true,
                ));
            }
            declarations.extend(["accepts_pointer", "thread_pointer_content"]);
        }
        "readonly" => {
            verify_pointer_shape_empty(pointer_shape, witness_mir_dir);
            let pmir = prod_mir_dir
                .unwrap_or_else(|| fail("thread-spec readonly requires <prod-mir-dir>"));
            // Verify EMULATE_ATOMIC_BOOL == false directly on host production MIR.
            let emulate =
                mir_blocks(&pmir.join("core.sync-atomic-EMULATE_ATOMIC_BOOL.built.after.mir"));
            let expected_emulate = BTreeMap::from([(
                "bb0".to_string(),
                vec!["_0 = const false;".to_string(), "return;".to_string()],
            )]);
            require(
                emulate == expected_emulate,
                "readonly bridge requires EMULATE_ATOMIC_BOOL == false",
            );
            for (ty, prefix) in [
                ("bool", "bool"),
                ("u32", "u32"),
                ("i64", "i64"),
                ("*mut T", "ptr"),
            ] {
                for m in ["from_ptr", "load"] {
                    functions.push((
                        ty,
                        "sync::atomic::ch7_readonly",
                        format!("ro_{prefix}_{m}"),
                        m.into(),
                        true,
                    ));
                }
                for m in ["store", "compare_exchange", "compare_exchange_weak"] {
                    functions.push((
                        ty,
                        "sync::atomic::ch7_readonly",
                        format!("ro_{prefix}_{m}"),
                        m.into(),
                        false,
                    ));
                }
            }
            // Also verify production store/CAS helper wrapper MIR for every remaining atomic integer type on this target.
            for (ty_key, owner) in &owners {
                if matches!(ty_key.as_str(), "bool" | "u32" | "i64" | "*mut T") {
                    continue;
                }
                for m in ["store", "compare_exchange", "compare_exchange_weak"] {
                    let pmir_path =
                        pmir.join(format!("core.sync-atomic-{owner}-{m}.built.after.mir"));
                    verify_ro_helper_mir(
                        &pmir_path,
                        &format!(
                            "// MIR for `sync::atomic::<impl Atomic<{ty_key}>>::{m}` after built"
                        ),
                        &format!("Atomic::<{ty_key}>::{m}"),
                        ty_key,
                        m,
                        true,
                    );
                }
            }
            declarations.extend([
                "valid_bool_byte",
                "is_bool_byte",
                "is_int_val",
                "accepts_int",
                "is_ptr_addr",
                "accepts_pointer",
                "ro_bool_content",
                "ro_int_content",
                "ro_bool_borrow",
                "ro_int_borrow",
                "rw_bool_content",
                "rw_int_content",
                "ro_ptr_thread_content",
                "ro_ptr_thread_borrow",
                "rw_ptr_thread_content",
            ]);
        }
        _ => return,
    }

    let atomic = read_text(&src_dir.join("sync/atomic.rs"));
    let mut out = vec!["mod sync { mod atomic {".to_string(), "/*@".to_string()];
    for decl in declarations {
        let source = if decl == "thread_pointer_content" {
            read_text(&src_dir.join("ch7_pointer.rs"))
        } else if matches!(
            decl,
            "ro_ptr_thread_content" | "ro_ptr_thread_borrow" | "rw_ptr_thread_content"
        ) {
            read_text(&src_dir.join("sync/atomic/ch7_readonly.rs"))
        } else {
            atomic.clone()
        };
        let extracted = extract_ghost_decl(&source, decl);
        out.push(
            extracted
                .replace("sync::atomic::accepts_pointer", "accepts_pointer")
                .replace("sync::atomic::is_ptr_addr", "is_ptr_addr"),
        );
    }
    out.push("@*/".into());

    let (calls, outgoing) = parse_edges_with_outgoing(&read_text(scope_file));
    for (ty, module, witness, method, direct_public) in functions {
        let mod_path = module.replace("::", "/");
        let text = read_text(&src_dir.join(format!("{mod_path}.rs")));
        let (fn_sig, mut clauses, body) = extract_witness_fn(&text, &witness);
        check_witness_generics(&witness, &fn_sig, ty, &method);
        let expected_params = fn_sig
            .split_once('(')
            .and_then(|(_, r)| r.split_once(')'))
            .map(|(p, _)| p.split(',').filter(|s| !s.trim().is_empty()).count())
            .unwrap_or_else(|| fail(format!("bad witness signature {fn_sig}")));
        let caller = format!("{module}::{witness}");
        let all_callees = outgoing.get(&caller).map(Vec::as_slice).unwrap_or(&[]);
        let non_ghost: Vec<&str> = all_callees
            .iter()
            .map(String::as_str)
            .filter(|c| *c != "VeriFast_ghost_command")
            .collect();
        if direct_public {
            check_forwarding_body(&fn_sig, &body, &method, ty);
            verify_witness_mir(
                witness_mir_dir,
                module,
                &witness,
                ty,
                &method,
                expected_params,
            );
            let public = format!("{PREFIX}{}::{method}", owners[ty]);
            let count = calls
                .get(&(caller.clone(), public.clone()))
                .map_or(0, Vec::len);
            require(count == 1, format!("{witness} must call {public}"));
            if ty == "*mut T" {
                let shape_count = calls
                    .get(&(caller.clone(), "intrinsics::ch7_pointer_shape".to_string()))
                    .map_or(0, Vec::len);
                require(
                    non_ghost.len() == 2 && shape_count == 1,
                    format!(
                        "{witness} has unexpected MIR call edges {:?} (expected only ch7_pointer_shape and {public})",
                        non_ghost
                    ),
                );
            } else {
                require(
                    non_ghost.len() == 1 && non_ghost[0] == public,
                    format!(
                        "{witness} has unexpected MIR call edges {:?} (expected only {public})",
                        non_ghost
                    ),
                );
            }
        } else {
            let pmir = prod_mir_dir.unwrap();
            check_ro_helper_source_body(ty, &method, &body);
            let wmir_path = witness_mir_dir.join(format!(
                "core.{}-{witness}.built.after.mir",
                module.replace("::", "-")
            ));
            verify_ro_helper_mir(
                &wmir_path,
                &format!("// MIR for `{module}::{witness}` after built"),
                &witness,
                ty,
                &method,
                false,
            );
            let owner = &owners[ty];
            let pmir_path = pmir.join(format!("core.sync-atomic-{owner}-{method}.built.after.mir"));
            verify_ro_helper_mir(
                &pmir_path,
                &format!("// MIR for `sync::atomic::<impl Atomic<{ty}>>::{method}` after built"),
                &format!("Atomic::<{ty}>::{method}"),
                ty,
                &method,
                true,
            );
            let as_ptr = format!("{PREFIX}{owner}::as_ptr");
            let helper = format!("{PREFIX}atomic_{method}");
            let mut actual_edges: Vec<&str> = non_ghost.clone();
            actual_edges.sort();
            let mut expected_edges: Vec<&str> = if ty == "bool" {
                vec![
                    as_ptr.as_str(),
                    "ptr::mut_ptr::{impl#0}::cast",
                    helper.as_str(),
                ]
            } else if ty == "*mut T" {
                vec![
                    "intrinsics::ch7_pointer_shape",
                    as_ptr.as_str(),
                    helper.as_str(),
                ]
            } else {
                vec![as_ptr.as_str(), helper.as_str()]
            };
            expected_edges.sort();
            require(
                actual_edges == expected_edges,
                format!(
                    "{witness} has unexpected MIR call edges {:?} (expected {:?})",
                    actual_edges, expected_edges
                ),
            );
        }

        let receiver = format!("Atomic<{ty}>");
        let mut sig = fn_sig
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
            .replace("crate::sync::atomic::", "")
            .replace("crate::result::Result", "std::result::Result")
            .replace("std::result::Result<", "Result<")
            .replace("Result<", "std::result::Result<");
        for alias in [
            "AtomicI8",
            "AtomicU8",
            "AtomicI16",
            "AtomicU16",
            "AtomicI32",
            "AtomicU32",
            "AtomicI64",
            "AtomicU64",
            "AtomicIsize",
            "AtomicUsize",
            "AtomicI128",
            "AtomicU128",
            "AtomicBool",
            "AtomicPtr<T>",
        ] {
            sig = sig.replace(alias, &receiver);
        }
        sig = sig.replace("( ", "(");
        if method != "from_ptr" {
            let old_recv = format!("(receiver: &{receiver}");
            let new_recv = format!("(self: &'a {receiver}");
            require(
                sig.contains(&old_recv),
                format!("expected receiver parameter `{old_recv}` in normalized signature `{sig}`"),
            );
            sig = sig.replacen(&old_recv, &new_recv, 1);
        }
        let paren = sig
            .find('(')
            .unwrap_or_else(|| fail(format!("missing '(' in {sig}")));
        let tail = sig[paren..].replace(", )", ")");
        let signature = if method == "from_ptr" {
            format!("unsafe fn from_ptr<'a>{tail}")
        } else {
            format!("fn {method}<'a>{tail}")
        };
        clauses = replace_ident_whole(&clauses, "receiver", "self")
            .replace("sync::atomic::", "std::sync::atomic::")
            .replace("result::Result_own", "std::result::Result_own")
            .replace(
                "thread_pointer_content",
                "std::sync::atomic::thread_pointer_content",
            )
            .replace(
                "ro_ptr_thread_content",
                "std::sync::atomic::ro_ptr_thread_content",
            )
            .replace(
                "ro_ptr_thread_borrow",
                "std::sync::atomic::ro_ptr_thread_borrow",
            )
            .replace(
                "rw_ptr_thread_content",
                "std::sync::atomic::rw_ptr_thread_content",
            );
        let impl_hdr = if ty == "*mut T" { "impl<T>" } else { "impl" };
        out.push(format!("{impl_hdr} {receiver} {{"));
        out.push(format!("{signature};"));
        out.push(clauses);
        out.push("}".into());
    }
    out.push("} }".into());
    println!("{}", out.join("\n"));
}

fn cmd_patch_audit(patch_file: &Path, audit_md: &Path) {
    let patch = read_text(patch_file);
    let mut starts: Vec<(String, usize)> = Vec::new();
    let mut current_path: Option<String> = None;
    for line in patch.lines() {
        if let Some(rest) = line.strip_prefix("diff --git ") {
            let (_, b_path) = rest
                .split_once(" b/")
                .unwrap_or_else(|| fail(format!("bad diff header: {line}")));
            current_path = Some(b_path.to_string());
        } else if let Some(rest) = line.strip_prefix("@@ -") {
            if let Some((_, after_plus)) = rest.split_once(" +") {
                let num_str: String = after_plus
                    .chars()
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                let n: usize = num_str
                    .parse()
                    .unwrap_or_else(|_| fail(format!("bad hunk header: {line}")));
                let path = current_path
                    .clone()
                    .unwrap_or_else(|| fail("hunk before diff header"));
                starts.push((path, n));
            }
        }
    }
    let audit = read_text(audit_md);
    let mut documented: Vec<(String, usize)> = Vec::new();
    for line in audit.lines() {
        if let Some(rest) = line.strip_prefix("| `") {
            if let Some((path, after)) = rest.split_once("` | ") {
                if let Some((nums, _)) = after.split_once(" |") {
                    if nums
                        .chars()
                        .all(|c| c.is_ascii_digit() || c == ',' || c == ' ')
                        && nums.chars().any(|c| c.is_ascii_digit())
                    {
                        for n in nums.split(", ") {
                            let val: usize = n
                                .trim()
                                .parse()
                                .unwrap_or_else(|_| fail(format!("bad audit line: {line}")));
                            documented.push((path.to_string(), val));
                        }
                    }
                }
            }
        }
    }
    starts.sort();
    documented.sort();
    require(
        !starts.is_empty() && documented == starts,
        "tool patch hunk audit differs from the unified diff",
    );
    let files: BTreeSet<&str> = starts.iter().map(|(p, _)| p.as_str()).collect();
    println!(
        "PASS tool patch audit ({} files, {} hunks)",
        files.len(),
        starts.len()
    );
}

fn parse_llvm_blocks(body: &str) -> BTreeMap<String, Vec<String>> {
    let mut blocks: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut cur_label = String::new();
    let mut cur_insts: Vec<String> = Vec::new();
    for raw in body.lines() {
        let no_comment = raw.split(';').next().unwrap_or("");
        let trimmed = no_comment.trim();
        if trimmed.is_empty() {
            continue;
        }
        // Basic block label starts at column 0 and ends with ':'
        if !no_comment.starts_with(' ') && !no_comment.starts_with('\t') {
            if let Some(label) = trimmed.strip_suffix(':') {
                if !cur_label.is_empty() {
                    blocks.insert(cur_label, std::mem::take(&mut cur_insts));
                }
                cur_label = label.to_string();
                continue;
            }
        }
        // Continuation line (e.g. "to label %bb1 unwind label %terminate" or landingpad clauses)
        if (no_comment.starts_with("          ")
            || no_comment.starts_with('\t')
            || trimmed.starts_with("to label ")
            || trimmed.starts_with("catch ")
            || trimmed.starts_with("filter ")
            || trimmed == "cleanup")
            && !cur_insts.is_empty()
        {
            let prev = cur_insts.last_mut().unwrap();
            prev.push(' ');
            prev.push_str(trimmed);
        } else {
            cur_insts.push(trimmed.to_string());
        }
    }
    if !cur_label.is_empty() {
        blocks.insert(cur_label, cur_insts);
    }
    blocks
}

/// Extract the direct `@symbol` callee from an LLVM IR `call` or `invoke` instruction.
/// Scans ONLY at delimiter depth 0 before the call argument list `(...)`, so global
/// symbols passed inside arguments (e.g. `call void @event(ptr @panic_cannot_unwind)`)
/// are never mistaken for the callee, and indirect `%fn(...)` calls return `None`.
fn extract_llvm_direct_callee(inst: &str) -> Option<&str> {
    let mut rest = inst.trim();
    if let Some((_, rhs)) = rest.split_once(" = ") {
        rest = rhs.trim_start();
    }
    for prefix in ["musttail ", "tail ", "notail "] {
        if let Some(after) = rest.strip_prefix(prefix) {
            rest = after.trim_start();
            break;
        }
    }
    let after_op = rest
        .strip_prefix("call ")
        .or_else(|| rest.strip_prefix("invoke "))?;

    let bytes = after_op.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if depth == 0 && (b == b'@' || b == b'%') {
            let is_global = b == b'@';
            let mut j = i + 1;
            let sym_start;
            let sym_end;
            if j < bytes.len() && bytes[j] == b'"' {
                j += 1;
                sym_start = j;
                while j < bytes.len() && bytes[j] != b'"' {
                    if bytes[j] == b'\\' {
                        j += 2;
                    } else {
                        j += 1;
                    }
                }
                if j >= bytes.len() {
                    return None;
                }
                sym_end = j;
                j += 1;
            } else {
                sym_start = j;
                while j < bytes.len()
                    && (bytes[j].is_ascii_alphanumeric()
                        || matches!(bytes[j], b'_' | b'$' | b'.' | b'-'))
                {
                    j += 1;
                }
                sym_end = j;
            }
            let mut k = j;
            while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < bytes.len() && bytes[k] == b'(' {
                return if is_global && sym_end > sym_start {
                    Some(&after_op[sym_start..sym_end])
                } else {
                    None
                };
            }
            i = j;
            continue;
        }
        match b {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Extract the defined `@symbol` name from an LLVM IR `define ... @name(...)` header.
fn extract_llvm_defined_symbol(header: &str) -> Option<&str> {
    let after_def = header.trim().strip_prefix("define ")?;
    let bytes = after_def.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            i = (i + 1).min(bytes.len());
            continue;
        }
        if depth == 0 && b == b'@' {
            let mut j = i + 1;
            let (s, e) = if j < bytes.len() && bytes[j] == b'"' {
                j += 1;
                let s = j;
                while j < bytes.len() && bytes[j] != b'"' {
                    j += if bytes[j] == b'\\' { 2 } else { 1 };
                }
                let e = j;
                if j < bytes.len() {
                    j += 1;
                }
                (s, e)
            } else {
                let s = j;
                while j < bytes.len()
                    && (bytes[j].is_ascii_alphanumeric()
                        || matches!(bytes[j], b'_' | b'$' | b'.' | b'-'))
                {
                    j += 1;
                }
                (s, j)
            };
            let mut k = j;
            while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < bytes.len() && bytes[k] == b'(' && e > s {
                return Some(&after_def[s..e]);
            }
            i = j;
            continue;
        }
        match b {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Decode an ASCII-only Rust v0 (`_R...`) or legacy (`_ZN...E`) mangled symbol into
/// its exact `(namespace, segment)` path and whether it is a generic instantiation.
/// Rejects RFC 2603 Punycode (`u`) Unicode-encoded segments so homoglyph modules can
/// never impersonate fixed ASCII boundaries like `platform::threading::join` or
/// `core::panicking::panic_cannot_unwind`.
fn decode_rust_symbol_path(sym: &str) -> Option<(Vec<(char, String)>, bool)> {
    fn parse_v0_ascii_ident(s: &str) -> Option<(String, &str)> {
        let mut r = s;
        if let Some(after_s) = r.strip_prefix('s') {
            let pos = after_s.find('_')?;
            if !after_s[..pos].bytes().all(|b| b.is_ascii_alphanumeric()) {
                return None;
            }
            r = &after_s[pos + 1..];
        }
        // Reject Punycode-encoded Unicode identifiers (`u<len>...`).
        if r.starts_with('u') {
            return None;
        }
        let len_end = r.find(|c: char| !c.is_ascii_digit()).unwrap_or(r.len());
        if len_end == 0 {
            return None;
        }
        let len: usize = r[..len_end].parse().ok()?;
        if len == 0 {
            return None;
        }
        r = &r[len_end..];
        if let Some(after_us) = r.strip_prefix('_') {
            r = after_us;
        }
        if r.len() < len {
            return None;
        }
        let ident = &r[..len];
        if !ident
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return None;
        }
        Some((ident.to_string(), &r[len..]))
    }

    fn parse_v0_path(s: &str) -> Option<(Vec<(char, String)>, &str)> {
        let mut chars = s.chars();
        match chars.next()? {
            'C' => {
                let (crate_name, rest) = parse_v0_ascii_ident(chars.as_str())?;
                Some((vec![('C', crate_name)], rest))
            }
            'N' => {
                let ns = chars.next()?;
                if !matches!(ns, 'v' | 't' | 'C' | 'c' | 's') {
                    return None;
                }
                let (mut segs, rest) = parse_v0_path(chars.as_str())?;
                let (ident, rest2) = parse_v0_ascii_ident(rest)?;
                segs.push((ns, ident));
                Some((segs, rest2))
            }
            _ => None,
        }
    }

    if let Some(rest) = sym.strip_prefix("_R") {
        if let Some(after_i) = rest.strip_prefix('I') {
            let (segs, tail) = parse_v0_path(after_i)?;
            if tail.is_empty() {
                return None;
            }
            if tail.ends_with('E') {
                return Some((segs, true));
            }
            // Cross-crate generic instantiation: `_RI<path><generic-args>E<instantiating-crate>`.
            if let Some((gen_args, inst_crate)) = tail.rsplit_once('E') {
                if !gen_args.is_empty() {
                    if let Some((c_segs, c_rem)) = parse_v0_path(inst_crate) {
                        if c_segs.len() == 1 && c_segs[0].0 == 'C' && c_rem.is_empty() {
                            return Some((segs, true));
                        }
                    }
                }
            }
            return None;
        }
        let (segs, tail) = parse_v0_path(rest)?;
        if tail.is_empty() {
            return Some((segs, false));
        }
        return None;
    }

    None
}

fn is_panic_cannot_unwind_sym(sym: &str) -> bool {
    match decode_rust_symbol_path(sym) {
        Some((segs, false)) if segs.len() == 3 => {
            segs[0].0 == 'C'
                && segs[1].0 == 't'
                && segs[2].0 == 'v'
                && segs[0].1 == "core"
                && segs[1].1 == "panicking"
                && segs[2].1 == "panic_cannot_unwind"
        }
        _ => false,
    }
}

fn is_platform_threading_sym(sym: &str, expected_callee: &str) -> bool {
    match decode_rust_symbol_path(sym) {
        Some((segs, _)) if segs.len() == 3 => {
            segs[0].0 == 'C'
                && segs[1].0 == 't'
                && segs[2].0 == 'v'
                && segs[0].1 == "platform"
                && segs[1].1 == "threading"
                && segs[2].1 == expected_callee
        }
        _ => false,
    }
}

fn check_unwind_terminates(wrapper: &str, blocks: &BTreeMap<String, Vec<String>>, start: &str) {
    fn dfs(
        wrapper: &str,
        blocks: &BTreeMap<String, Vec<String>>,
        label: &str,
        seen_abort: bool,
        active: &mut HashSet<String>,
    ) {
        require(
            !active.contains(label),
            format!("{wrapper}: cycle in unwind handler at %{label}"),
        );
        let insts = blocks
            .get(label)
            .unwrap_or_else(|| fail(format!("{wrapper}: missing unwind target block %{label}")));
        active.insert(label.to_string());
        let mut aborted = seen_abort;
        let mut terminated = false;
        for inst in insts {
            if inst.starts_with("resume ") || inst == "resume" {
                fail(format!(
                    "{wrapper}: unwind path from invoke reaches resume at %{label}"
                ));
            }
            if inst.starts_with("ret ") || inst == "ret" {
                fail(format!(
                    "{wrapper}: unwind path from invoke returns normally at %{label}"
                ));
            }
            if let Some(callee) = extract_llvm_direct_callee(inst) {
                if is_panic_cannot_unwind_sym(callee) {
                    aborted = true;
                }
            }
            if inst == "unreachable" {
                require(
                    aborted,
                    format!(
                        "{wrapper}: unwind path reached unreachable without panic_cannot_unwind at %{label}"
                    ),
                );
                terminated = true;
                break;
            }
            if inst.starts_with("br ") {
                let mut targets = Vec::new();
                let mut rest = inst.as_str();
                while let Some(pos) = rest.find("label %") {
                    let after = &rest[pos + "label %".len()..];
                    let end = after
                        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
                        .unwrap_or(after.len());
                    if end > 0 {
                        targets.push(&after[..end]);
                    }
                    rest = &after[end..];
                }
                require(
                    !targets.is_empty(),
                    format!("{wrapper}: malformed branch in %{label}: {inst}"),
                );
                for t in targets {
                    dfs(wrapper, blocks, t, aborted, active);
                }
                terminated = true;
                break;
            }
        }
        require(
            terminated,
            format!("{wrapper}: unwind block %{label} did not terminate in abort/unreachable"),
        );
        active.remove(label);
    }

    let mut active = HashSet::new();
    dfs(wrapper, blocks, start, false, &mut active);
}

fn cmd_check_ir(ir_file: &Path, specs: &[String]) {
    let text = read_text(ir_file);
    let mut defs: Vec<(String, String)> = Vec::new();
    let mut cur_hdr: Option<String> = None;
    let mut cur_body = String::new();
    for line in text.lines() {
        if cur_hdr.is_none() {
            if line.starts_with("define ") && line.ends_with('{') {
                cur_hdr = Some(line.to_string());
                cur_body.clear();
            }
        } else if line == "}" {
            defs.push((cur_hdr.take().unwrap(), std::mem::take(&mut cur_body)));
        } else {
            cur_body.push_str(line);
            cur_body.push('\n');
        }
    }
    for spec in specs {
        let (wrapper, expected_callee) = spec
            .split_once(':')
            .unwrap_or_else(|| fail(format!("check-ir expects wrapper:callee, got {spec}")));
        let matched: Vec<&(String, String)> = defs
            .iter()
            .filter(|(h, _)| {
                extract_llvm_defined_symbol(h).is_some_and(|sym| {
                    sym == wrapper
                        || decode_rust_symbol_path(sym).is_some_and(|(segs, _)| {
                            segs.last().map(|(_, n)| n.as_str()) == Some(wrapper)
                        })
                })
            })
            .collect();
        require(
            matched.len() == 1,
            format!(
                "expected 1 LLVM IR definition for {wrapper}, found {}",
                matched.len()
            ),
        );
        let blocks = parse_llvm_blocks(&matched[0].1);
        let mut saw_platform_invoke = false;
        let mut invoke_count = 0usize;
        for insts in blocks.values() {
            for inst in insts {
                if inst.starts_with("invoke ") || inst.contains(" = invoke ") {
                    invoke_count += 1;
                    let unw_pos = inst.find("unwind label %").unwrap_or_else(|| {
                        fail(format!("{wrapper}: invoke missing unwind label: {inst}"))
                    });
                    let after_unw = &inst[unw_pos + "unwind label %".len()..];
                    let end = after_unw
                        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
                        .unwrap_or(after_unw.len());
                    let unw_label = &after_unw[..end];
                    require(
                        !unw_label.is_empty(),
                        format!("{wrapper}: empty unwind label: {inst}"),
                    );
                    check_unwind_terminates(wrapper, &blocks, unw_label);
                    if let Some(callee_sym) = extract_llvm_direct_callee(inst) {
                        if is_platform_threading_sym(callee_sym, expected_callee) {
                            saw_platform_invoke = true;
                        }
                    }
                }
            }
        }
        require(
            invoke_count > 0 && saw_platform_invoke,
            format!(
                "{wrapper}: did not find platform {expected_callee} invoke with verified abort unwind"
            ),
        );
    }
}

fn byte_offset_to_line_col(src: &str, offset: usize) -> (usize, usize) {
    let prefix = &src[..offset];
    let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let col = match prefix.rfind('\n') {
        Some(nl) => offset - nl,
        None => offset + 1,
    };
    (line, col)
}

fn extract_delimited_body(src: &str, toks: &[LexTok], open_idx: usize) -> String {
    require(
        open_idx < toks.len() && toks[open_idx].kind == TokKind::Punct('{'),
        "expected '{' to start body",
    );
    let body_start = toks[open_idx].end;
    let mut depth = 1usize;
    let mut i = open_idx + 1;
    while i < toks.len() && depth > 0 {
        match toks[i].kind {
            TokKind::Punct('{') => depth += 1,
            TokKind::Punct('}') => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    require(depth == 0, "unclosed '{' body");
    src[body_start..toks[i - 1].start].to_string()
}

fn check_straight_line_tokens(
    label: &str,
    body: &str,
    body_toks: &[LexTok],
    allowed_macros: &[&str],
) {
    for (idx, tok) in body_toks.iter().enumerate() {
        if let Some(id) = tok.ident_name(body) {
            if matches!(
                id,
                "if" | "else"
                    | "match"
                    | "loop"
                    | "while"
                    | "for"
                    | "return"
                    | "break"
                    | "continue"
                    | "fn"
                    | "async"
                    | "await"
            ) {
                fail(format!(
                    "{label}: control-flow keyword `{id}` is forbidden in straight-line post-call harness"
                ));
            }
        }
        if tok.kind == TokKind::Punct('?') || tok.kind == TokKind::Punct('|') {
            fail(format!(
                "{label}: operator `{}` is forbidden in straight-line post-call harness",
                tok.text(body)
            ));
        }
        if tok.kind == TokKind::Punct('&')
            && idx + 1 < body_toks.len()
            && body_toks[idx + 1].kind == TokKind::Punct('&')
            && tok.end == body_toks[idx + 1].start
        {
            fail(format!(
                "{label}: short-circuit `&&` is forbidden in straight-line post-call harness"
            ));
        }
        // Reject ANY unapproved macro invocation (`foo!(...)` or `$m!(...)`) so helper macros
        // cannot hide branching, early returns, or conditional execution.
        if tok.kind == TokKind::Punct('!')
            && idx + 1 < body_toks.len()
            && matches!(body_toks[idx + 1].kind, TokKind::Punct('(' | '[' | '{'))
        {
            let mname = if idx >= 1 {
                if let Some(id) = body_toks[idx - 1].ident_name(body) {
                    if idx >= 2 && body_toks[idx - 2].kind == TokKind::Punct('$') {
                        format!("${id}")
                    } else {
                        id.to_string()
                    }
                } else {
                    String::from("<unknown>")
                }
            } else {
                String::from("<unknown>")
            };
            require(
                allowed_macros.contains(&mname.as_str()),
                format!(
                    "{label}: unapproved macro invocation `{mname}!` is forbidden in straight-line post-call harness"
                ),
            );
        }
    }
}

/// Split a straight-line Rust function body into top-level statements (at delimiter depth 0).
fn split_top_level_stmts(body: &str, toks: &[LexTok]) -> Vec<String> {
    let mut stmts = Vec::new();
    let mut brace = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut stmt_start: Option<usize> = None;

    for (i, tok) in toks.iter().enumerate() {
        if matches!(tok.kind, TokKind::GhostLine | TokKind::GhostBlock) {
            continue;
        }
        if stmt_start.is_none() {
            stmt_start = Some(tok.start);
        }
        match tok.kind {
            TokKind::Punct('{') => brace += 1,
            TokKind::Punct('}') => {
                brace = brace.saturating_sub(1);
                if brace == 0 && paren == 0 && bracket == 0 {
                    // A top-level `{ ... }` block (e.g. `#[cfg(...)] { ... }`) terminates a statement
                    // unless immediately followed by `;` (e.g. `let _ = unsafe { ... };`).
                    let next_semi = toks
                        .get(i + 1)
                        .is_some_and(|t| t.kind == TokKind::Punct(';'));
                    if !next_semi {
                        if let Some(s) = stmt_start.take() {
                            let st = strip_ghost(&body[s..tok.end]);
                            if !st.is_empty() {
                                stmts.push(st);
                            }
                        }
                    }
                }
            }
            TokKind::Punct('(') => paren += 1,
            TokKind::Punct(')') => paren = paren.saturating_sub(1),
            TokKind::Punct('[') => bracket += 1,
            TokKind::Punct(']') => bracket = bracket.saturating_sub(1),
            TokKind::Punct(';') if brace == 0 && paren == 0 && bracket == 0 => {
                if let Some(s) = stmt_start.take() {
                    let st = strip_ghost(&body[s..tok.end]);
                    if !st.is_empty() {
                        stmts.push(st);
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(s) = stmt_start {
        let st = strip_ghost(&body[s..]);
        if !st.is_empty() {
            stmts.push(st);
        }
    }
    stmts
}

fn verify_post_call_cover_in_source(
    src: &str,
    toks: &[LexTok],
    kind: &str,
    name: &str,
    fn_selector: &str,
    call_needle: &str,
    desc: &str,
    allowed_macros: &[&str],
) {
    let mut fn_bodies = Vec::new();
    let mut i = 0;
    while i + 2 < toks.len() {
        if kind == "macro"
            && toks[i].kind == TokKind::Ident
            && toks[i].text(src) == "macro_rules"
            && toks[i + 1].kind == TokKind::Punct('!')
            && toks[i + 2].kind == TokKind::Ident
            && toks[i + 2].text(src) == name
        {
            let mut j = i + 3;
            while j < toks.len() && toks[j].kind != TokKind::Punct('{') {
                j += 1;
            }
            let macro_body = extract_delimited_body(src, toks, j);
            let mtoks = lex_rust(&macro_body);
            let mut k = 0;
            while k + 1 < mtoks.len() {
                if mtoks[k].kind == TokKind::Ident && mtoks[k].text(&macro_body) == "fn" {
                    let matched_fn = if let Some(var) = fn_selector.strip_prefix('$') {
                        k + 2 < mtoks.len()
                            && mtoks[k + 1].kind == TokKind::Punct('$')
                            && mtoks[k + 2].ident_name(&macro_body) == Some(var)
                    } else {
                        mtoks[k + 1].ident_name(&macro_body) == Some(fn_selector)
                    };
                    if matched_fn {
                        let mut b = k + 2;
                        while b < mtoks.len() && mtoks[b].kind != TokKind::Punct('{') {
                            b += 1;
                        }
                        fn_bodies.push(extract_delimited_body(&macro_body, &mtoks, b));
                        k = b + 1;
                        continue;
                    }
                }
                k += 1;
            }
            i = j + 1;
            continue;
        }
        if kind == "fn"
            && toks[i].kind == TokKind::Ident
            && toks[i].text(src) == "fn"
            && toks[i + 1].ident_name(src) == Some(name)
        {
            let mut j = i + 2;
            while j < toks.len() && toks[j].kind != TokKind::Punct('{') {
                j += 1;
            }
            fn_bodies.push(extract_delimited_body(src, toks, j));
            i = j + 1;
            continue;
        }
        i += 1;
    }
    require(
        fn_bodies.len() == 1,
        format!(
            "expected 1 {kind} harness body for {name} ({fn_selector}), found {}",
            fn_bodies.len()
        ),
    );
    let body = &fn_bodies[0];
    let body_toks = lex_rust(body);
    let label = format!("{kind} {name}");
    check_straight_line_tokens(&label, body, &body_toks, allowed_macros);
    if allowed_macros.is_empty() {
        require(
            !body_toks.iter().any(|t| t.kind == TokKind::Punct('#')),
            format!(
                "{label}: attributes/cfg are forbidden inside straight-line atomic.rs harness body"
            ),
        );
    }

    let stmts = split_top_level_stmts(body, &body_toks);
    require(
        stmts.len() >= 2,
        format!(
            "{label}: expected at least call + post-call cover statements, found {}",
            stmts.len()
        ),
    );
    let expected_cover = format!("kani::cover(true, \"{desc}\");");
    require(
        stmts.last().is_some_and(|s| is_exact_cover_stmt(s, desc)),
        format!(
            "{label}: final unconditional statement must be `{expected_cover}`, found `{}`",
            stmts.last().map(String::as_str).unwrap_or("")
        ),
    );
    for earlier in &stmts[..stmts.len() - 1] {
        require(
            !earlier.contains("kani::cover"),
            format!("{label}: unexpected earlier kani::cover before final statement: {earlier}"),
        );
    }
    let prev_stmt = &stmts[stmts.len() - 2];
    require(
        prev_stmt.contains(call_needle),
        format!(
            "{label}: statement immediately preceding `{expected_cover}` must invoke `{call_needle}`, found `{prev_stmt}`"
        ),
    );
}

fn normalize_rust_tokens(src: &str) -> Vec<String> {
    lex_rust(src)
        .into_iter()
        .filter(|t| !matches!(t.kind, TokKind::GhostLine | TokKind::GhostBlock))
        .map(|t| t.text(src).to_string())
        .collect()
}

fn is_exact_cover_stmt(stmt: &str, desc: &str) -> bool {
    let got = normalize_rust_tokens(stmt);
    let plain = normalize_rust_tokens(&format!("kani::cover(true, \"{desc}\");"));
    let trailing = normalize_rust_tokens(&format!("kani::cover(true, \"{desc}\",);"));
    got == plain || got == trailing
}

fn extract_unique_macro_body(src: &str, toks: &[LexTok], macro_name: &str) -> String {
    let mut hits = Vec::new();
    let mut i = 0;
    while i + 2 < toks.len() {
        if toks[i].kind == TokKind::Ident
            && toks[i].text(src) == "macro_rules"
            && toks[i + 1].kind == TokKind::Punct('!')
            && toks[i + 2].kind == TokKind::Ident
            && toks[i + 2].text(src) == macro_name
        {
            let mut j = i + 3;
            while j < toks.len() && toks[j].kind != TokKind::Punct('{') {
                j += 1;
            }
            hits.push(extract_delimited_body(src, toks, j));
            i = j + 1;
            continue;
        }
        i += 1;
    }
    require(
        hits.len() == 1,
        format!("expected 1 helper macro {macro_name}, found {}", hits.len()),
    );
    hits.pop().unwrap()
}

fn extract_macro_single_arm_rhs(macro_name: &str, macro_body: &str) -> String {
    let toks = lex_rust(macro_body);
    let mut rhs_bodies = Vec::new();
    let mut i = 0;
    while i + 2 < toks.len() {
        if toks[i].kind == TokKind::Punct('=') && toks[i + 1].kind == TokKind::Punct('>') {
            let mut j = i + 2;
            while j < toks.len() && matches!(toks[j].kind, TokKind::GhostLine | TokKind::GhostBlock)
            {
                j += 1;
            }
            require(
                j < toks.len() && toks[j].kind == TokKind::Punct('{'),
                format!("macro {macro_name}: expected '{{' after '=>'"),
            );
            rhs_bodies.push(extract_delimited_body(macro_body, &toks, j));
            i = j + 1;
            continue;
        }
        i += 1;
    }
    require(
        rhs_bodies.len() == 1,
        format!(
            "macro {macro_name}: expected exactly 1 rule arm, found {}",
            rhs_bodies.len()
        ),
    );
    rhs_bodies.pop().unwrap()
}

fn verify_atomic_width_matrix_macro(
    src: &str,
    toks: &[LexTok],
    macro_name: &str,
    cfg_key: &str,
    expected_int_types: &BTreeSet<String>,
) {
    let macro_body = extract_unique_macro_body(src, toks, macro_name);
    let btoks = lex_rust(&macro_body);
    check_straight_line_tokens(
        &format!("macro {macro_name}"),
        &macro_body,
        &btoks,
        &["$call"],
    );

    let rhs = extract_macro_single_arm_rhs(macro_name, &macro_body);
    let rtoks = lex_rust(&rhs);
    let stmts = split_top_level_stmts(&rhs, &rtoks);
    let canonical = [
        ("8", "i8", "u8"),
        ("16", "i16", "u16"),
        ("32", "i32", "u32"),
        ("64", "i64", "u64"),
        ("128", "i128", "u128"),
        ("ptr", "isize", "usize"),
    ];
    require(
        stmts.len() == canonical.len(),
        format!(
            "macro {macro_name}: expected {} width arms, found {}",
            canonical.len(),
            stmts.len()
        ),
    );

    let mut seen_widths: BTreeSet<String> = BTreeSet::new();
    let mut covered_types: BTreeSet<String> = BTreeSet::new();
    for (idx, (width, signed_ty, unsigned_ty)) in canonical.iter().enumerate() {
        let want_stmt = format!(
            "#[cfg({cfg_key} = \"{width}\")] {{ $call!({signed_ty}, $($args)*); $call!({unsigned_ty}, $($args)*); }}"
        );
        let got_toks = normalize_rust_tokens(&stmts[idx]);
        let want_toks = normalize_rust_tokens(&want_stmt);
        require(
            got_toks == want_toks,
            format!(
                "macro {macro_name} arm {idx}: expected `{want_stmt}`, found `{}`",
                stmts[idx]
            ),
        );
        require(
            seen_widths.insert((*width).to_string()),
            format!("macro {macro_name}: duplicate width {width}"),
        );
        covered_types.insert((*signed_ty).to_string());
        covered_types.insert((*unsigned_ty).to_string());
    }
    for ty in expected_int_types {
        require(
            covered_types.contains(ty),
            format!("macro {macro_name}: missing expected target integer type {ty}"),
        );
    }
}

fn verify_intrinsic_call_macro(src: &str, toks: &[LexTok], macro_name: &str, call_needle: &str) {
    let macro_body = extract_unique_macro_body(src, toks, macro_name);
    let btoks = lex_rust(&macro_body);
    check_straight_line_tokens(&format!("macro {macro_name}"), &macro_body, &btoks, &[]);
    require(
        !btoks.iter().any(|t| t.kind == TokKind::Punct('#')),
        format!("macro {macro_name}: attributes/cfg are forbidden inside call helper"),
    );
    let rhs = extract_macro_single_arm_rhs(macro_name, &macro_body);
    require(
        normalize_rust_tokens(&rhs)
            .windows(normalize_rust_tokens(call_needle).len())
            .any(|w| w == normalize_rust_tokens(call_needle).as_slice()),
        format!("macro {macro_name}: missing expected call `{call_needle}`"),
    );
}

fn verify_intrinsic_harness_macro(
    src: &str,
    toks: &[LexTok],
    macro_name: &str,
    matrix_macro: &str,
    expected_matrix_stmt: &str,
    ptr_cfg_key: &str,
    expected_ptr_call: &str,
    cover_desc: &str,
) {
    let macro_body = extract_unique_macro_body(src, toks, macro_name);
    let mtoks = lex_rust(&macro_body);
    let mut fn_bodies = Vec::new();
    let mut k = 0;
    while k + 2 < mtoks.len() {
        if mtoks[k].kind == TokKind::Ident
            && mtoks[k].text(&macro_body) == "fn"
            && mtoks[k + 1].kind == TokKind::Punct('$')
            && mtoks[k + 2].ident_name(&macro_body) == Some("name")
        {
            let mut b = k + 3;
            while b < mtoks.len() && mtoks[b].kind != TokKind::Punct('{') {
                b += 1;
            }
            fn_bodies.push(extract_delimited_body(&macro_body, &mtoks, b));
            k = b + 1;
            continue;
        }
        k += 1;
    }
    require(
        fn_bodies.len() == 1,
        format!(
            "macro {macro_name}: expected 1 fn $name body, found {}",
            fn_bodies.len()
        ),
    );
    let body = &fn_bodies[0];
    let btoks = lex_rust(body);
    let label = format!("macro {macro_name}");
    check_straight_line_tokens(&label, body, &btoks, &[matrix_macro]);
    let stmts = split_top_level_stmts(body, &btoks);
    require(
        stmts.len() == 3,
        format!(
            "{label}: expected exactly 3 statements (integer matrix + ptr block + cover), found {}",
            stmts.len()
        ),
    );
    require(
        normalize_rust_tokens(&stmts[0]) == normalize_rust_tokens(expected_matrix_stmt),
        format!(
            "{label}: statement 0 must be `{expected_matrix_stmt}`, found `{}`",
            stmts[0]
        ),
    );

    // Statement 1 must be `#[cfg(<ptr_cfg_key> = "ptr")] { ... }` with no inner `#` and exact pointer wrapper call.
    let ptoks = lex_rust(&stmts[1]);
    let brace_idx = ptoks
        .iter()
        .position(|t| t.kind == TokKind::Punct('{'))
        .unwrap_or_else(|| {
            fail(format!(
                "{label}: statement 1 missing ptr block '{{': {}",
                stmts[1]
            ))
        });
    let prefix_toks: Vec<String> = ptoks[..brace_idx]
        .iter()
        .filter(|t| !matches!(t.kind, TokKind::GhostLine | TokKind::GhostBlock))
        .map(|t| t.text(&stmts[1]).to_string())
        .collect();
    let want_prefix = normalize_rust_tokens(&format!("#[cfg({ptr_cfg_key} = \"ptr\")]"));
    require(
        prefix_toks == want_prefix,
        format!(
            "{label}: statement 1 must start with `#[cfg({ptr_cfg_key} = \"ptr\")]`, found `{}`",
            stmts[1]
        ),
    );
    let ptr_body = extract_delimited_body(&stmts[1], &ptoks, brace_idx);
    let ptr_body_toks = lex_rust(&ptr_body);
    check_straight_line_tokens(
        &format!("{label} ptr block"),
        &ptr_body,
        &ptr_body_toks,
        &[],
    );
    require(
        !ptr_body_toks.iter().any(|t| t.kind == TokKind::Punct('#')),
        format!("{label}: nested attributes/cfg are forbidden inside ptr block"),
    );
    let ptr_norm = normalize_rust_tokens(&ptr_body);
    let call_norm = normalize_rust_tokens(expected_ptr_call);
    require(
        ptr_norm
            .windows(call_norm.len())
            .any(|w| w == call_norm.as_slice()),
        format!("{label}: ptr block missing expected call `{expected_ptr_call}`"),
    );

    let expected_cover = format!("kani::cover(true, \"{cover_desc}\");");
    require(
        is_exact_cover_stmt(&stmts[2], cover_desc),
        format!(
            "{label}: final unconditional statement must be `{expected_cover}`, found `{}`",
            stmts[2]
        ),
    );
}

fn verify_atomic_rs_width_matrix_macro(
    src: &str,
    toks: &[LexTok],
    macro_name: &str,
    cfg_key: &str,
    expected_int_types: &BTreeSet<String>,
) {
    let macro_body = extract_unique_macro_body(src, toks, macro_name);
    let btoks = lex_rust(&macro_body);
    check_straight_line_tokens(
        &format!("macro {macro_name}"),
        &macro_body,
        &btoks,
        &["$mac"],
    );

    let rhs = extract_macro_single_arm_rhs(macro_name, &macro_body);
    let rtoks = lex_rust(&rhs);
    let stmts = split_top_level_stmts(&rhs, &rtoks);
    let canonical = [
        ("8", "check_i8", "AtomicI8", "i8"),
        ("8", "check_u8", "AtomicU8", "u8"),
        ("16", "check_i16", "AtomicI16", "i16"),
        ("16", "check_u16", "AtomicU16", "u16"),
        ("32", "check_i32", "AtomicI32", "i32"),
        ("32", "check_u32", "AtomicU32", "u32"),
        ("64", "check_i64", "AtomicI64", "i64"),
        ("64", "check_u64", "AtomicU64", "u64"),
        ("128", "check_i128", "AtomicI128", "i128"),
        ("128", "check_u128", "AtomicU128", "u128"),
        ("ptr", "check_isize", "AtomicIsize", "isize"),
        ("ptr", "check_usize", "AtomicUsize", "usize"),
    ];
    require(
        stmts.len() == canonical.len(),
        format!(
            "macro {macro_name}: expected {} type arms, found {}",
            canonical.len(),
            stmts.len()
        ),
    );
    let mut covered_types: BTreeSet<String> = BTreeSet::new();
    for (idx, (width, mod_name, atomic_ty, int_ty)) in canonical.iter().enumerate() {
        let want_stmt = format!(
            "#[cfg({cfg_key} = \"{width}\")] $mac!({mod_name}, {atomic_ty}, {int_ty} $(, $args)*);"
        );
        require(
            normalize_rust_tokens(&stmts[idx]) == normalize_rust_tokens(&want_stmt),
            format!(
                "macro {macro_name} arm {idx}: expected `{want_stmt}`, found `{}`",
                stmts[idx]
            ),
        );
        covered_types.insert((*int_ty).to_string());
    }
    for ty in expected_int_types {
        require(
            covered_types.contains(ty),
            format!("macro {macro_name}: missing expected target integer type {ty}"),
        );
    }
}

fn verify_intrinsic_cxchg_order_macros(src: &str, toks: &[LexTok]) {
    let fail_body = extract_unique_macro_body(src, toks, "atomic_cxchg_fail_orders");
    let fail_rhs = extract_macro_single_arm_rhs("atomic_cxchg_fail_orders", &fail_body);
    let fail_stmts = split_top_level_stmts(&fail_rhs, &lex_rust(&fail_rhs));
    let expected_fail = [
        "atomic_cxchg_harness!($r, $wrapper, $succ, AtomicOrdering::Relaxed);",
        "atomic_cxchg_harness!($a, $wrapper, $succ, AtomicOrdering::Acquire);",
        "atomic_cxchg_harness!($s, $wrapper, $succ, AtomicOrdering::SeqCst);",
    ];
    require(
        fail_stmts.len() == expected_fail.len(),
        format!(
            "macro atomic_cxchg_fail_orders: expected {} arms, found {}",
            expected_fail.len(),
            fail_stmts.len()
        ),
    );
    for (idx, want) in expected_fail.iter().enumerate() {
        require(
            normalize_rust_tokens(&fail_stmts[idx]) == normalize_rust_tokens(want),
            format!(
                "macro atomic_cxchg_fail_orders arm {idx}: expected `{want}`, found `{}`",
                fail_stmts[idx]
            ),
        );
    }

    let ord_body = extract_unique_macro_body(src, toks, "atomic_cxchg_orders");
    let ord_rhs = extract_macro_single_arm_rhs("atomic_cxchg_orders", &ord_body);
    let ord_toks = lex_rust(&ord_rhs);
    let brace_idx = ord_toks
        .iter()
        .position(|t| t.kind == TokKind::Punct('{'))
        .unwrap_or_else(|| fail("macro atomic_cxchg_orders: missing mod body '{'".to_string()));
    let mod_body = extract_delimited_body(&ord_rhs, &ord_toks, brace_idx);
    let mod_stmts = split_top_level_stmts(&mod_body, &lex_rust(&mod_body));
    let expected_succ = [
        ("Relaxed", "relaxed"),
        ("Acquire", "acquire"),
        ("Release", "release"),
        ("AcqRel", "acqrel"),
        ("SeqCst", "seqcst"),
    ];
    require(
        mod_stmts.len() == 1 + expected_succ.len(),
        format!(
            "macro atomic_cxchg_orders: expected {} statements in mod body, found {}",
            1 + expected_succ.len(),
            mod_stmts.len()
        ),
    );
    require(
        normalize_rust_tokens(&mod_stmts[0]) == normalize_rust_tokens("use super::*;"),
        format!(
            "macro atomic_cxchg_orders: expected `use super::*;`, found `{}`",
            mod_stmts[0]
        ),
    );
    for (idx, (ord_variant, slug)) in expected_succ.iter().enumerate() {
        let want = format!(
            "atomic_cxchg_fail_orders!($wrapper, AtomicOrdering::{ord_variant}, {slug}_relaxed, {slug}_acquire, {slug}_seqcst);"
        );
        require(
            normalize_rust_tokens(&mod_stmts[idx + 1]) == normalize_rust_tokens(&want),
            format!(
                "macro atomic_cxchg_orders arm {idx}: expected `{want}`, found `{}`",
                mod_stmts[idx + 1]
            ),
        );
    }
}

fn kani_ordering_path(slug: &str) -> &'static str {
    match slug {
        "relaxed" => "AtomicOrdering::Relaxed",
        "acquire" => "AtomicOrdering::Acquire",
        "release" => "AtomicOrdering::Release",
        "acqrel" => "AtomicOrdering::AcqRel",
        "seqcst" => "AtomicOrdering::SeqCst",
        _ => fail(format!("unknown Kani AtomicOrdering slug: {slug}")),
    }
}

fn find_macro_call_loc(
    src: &str,
    toks: &[LexTok],
    macro_name: &str,
    arg_prefixes: &[&str],
) -> (usize, usize) {
    let mut hits = Vec::new();
    let mut i = 0;
    while i + 2 < toks.len() {
        if toks[i].kind == TokKind::Ident
            && toks[i].text(src) == macro_name
            && toks[i + 1].kind == TokKind::Punct('!')
            && toks[i + 2].kind == TokKind::Punct('(')
        {
            // Collect top-level comma-separated argument slices inside `(...)`.
            let mut j = i + 3;
            let mut depth = 1usize;
            let mut arg_start = if j < toks.len() {
                toks[j].start
            } else {
                toks[i + 2].end
            };
            let mut args: Vec<String> = Vec::new();
            while j < toks.len() && depth > 0 {
                match toks[j].kind {
                    TokKind::Punct('(' | '[' | '{') => depth += 1,
                    TokKind::Punct(')' | ']' | '}') => {
                        depth -= 1;
                        if depth == 0 {
                            let s = strip_ghost(&src[arg_start..toks[j].start]);
                            if !s.is_empty() {
                                args.push(s);
                            }
                        }
                    }
                    TokKind::Punct(',') if depth == 1 => {
                        args.push(strip_ghost(&src[arg_start..toks[j].start]));
                        if j + 1 < toks.len() {
                            arg_start = toks[j + 1].start;
                        }
                    }
                    _ => {}
                }
                j += 1;
            }
            if args.len() >= arg_prefixes.len()
                && arg_prefixes
                    .iter()
                    .enumerate()
                    .all(|(k, want)| args[k] == *want)
            {
                hits.push(byte_offset_to_line_col(src, toks[i].start));
            }
            i = j;
            continue;
        }
        i += 1;
    }
    require(
        hits.len() == 1,
        format!(
            "expected 1 invocation of {macro_name}!({:?}), found {}",
            arg_prefixes,
            hits.len()
        ),
    );
    hits[0]
}

fn expected_kani_cover(
    harness: &str,
    atomic_src: &str,
    atomic_toks: &[LexTok],
    intr_src: &str,
    intr_toks: &[LexTok],
) -> (&'static str, &'static str, usize, usize) {
    if let Some(short) = harness.strip_prefix("sync::atomic::verify::") {
        if short == "check_from_ptr::check_isize" || short == "check_from_ptr::check_usize" {
            let (line, col) = find_macro_call_loc(
                atomic_src,
                atomic_toks,
                "for_atomic_load_store_ints",
                &["from_ptr_harness"],
            );
            return (
                "integer from_ptr: reached after call",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if short == "check_atomic_load::check_ptr" {
            let (line, col) =
                find_macro_call_loc(atomic_src, atomic_toks, "load_harness", &["check_ptr"]);
            return (
                "atomic_load: reached after call",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if short.starts_with("check_atomic_load::check_") {
            let (line, col) = find_macro_call_loc(
                atomic_src,
                atomic_toks,
                "for_atomic_load_store_ints",
                &["load_harness"],
            );
            return (
                "atomic_load: reached after call",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if let Some(method) = short.strip_prefix("rmw::check_bool::") {
            let (line, col) =
                find_macro_call_loc(atomic_src, atomic_toks, "rmw_contract", &["bool", method]);
            return (
                "atomic operation returned",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if let Some(method) = short.strip_prefix("rmw::check_ptr::") {
            let (line, col) =
                find_macro_call_loc(atomic_src, atomic_toks, "rmw_contract", &["*mut T", method]);
            return (
                "atomic operation returned",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if let Some(rest) = short.strip_prefix("rmw::") {
            if let Some((module, _method)) = rest.split_once("::") {
                if module.starts_with("check_") {
                    let (line, col) = find_macro_call_loc(
                        atomic_src,
                        atomic_toks,
                        "for_atomic_ints",
                        &["integer_rmw_contracts"],
                    );
                    return (
                        "atomic operation returned",
                        "library/core/src/sync/atomic.rs",
                        line,
                        col,
                    );
                }
            }
        }
        if short == "check_safe_load_store::check_bool::load" {
            let (line, col) = find_macro_call_loc(
                atomic_src,
                atomic_toks,
                "safe_load_store_harness",
                &["check_bool"],
            );
            return (
                "safe atomic load: reached after call",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if short == "check_safe_load_store::check_ptr::load" {
            let (line, col) = find_macro_call_loc(
                atomic_src,
                atomic_toks,
                "safe_load_store_harness",
                &["check_ptr"],
            );
            return (
                "safe atomic load: reached after call",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if short.starts_with("check_safe_load_store::check_") && short.ends_with("::load") {
            let (line, col) = find_macro_call_loc(
                atomic_src,
                atomic_toks,
                "for_atomic_load_store_ints",
                &["safe_load_store_harness"],
            );
            return (
                "safe atomic load: reached after call",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
        if short == "check_safe_compare_exchange::check_bool::compare_exchange" {
            let (line, col) = find_macro_call_loc(
                atomic_src,
                atomic_toks,
                "safe_compare_exchange_harness",
                &["check_bool"],
            );
            return (
                "safe atomic compare-exchange: reached after call",
                "library/core/src/sync/atomic.rs",
                line,
                col,
            );
        }
    } else if let Some(short) = harness.strip_prefix("intrinsics::verify::") {
        if let Some(ord) = short.strip_prefix("check_atomic_store::") {
            let ord_path = kani_ordering_path(ord);
            let (line, col) = find_macro_call_loc(
                intr_src,
                intr_toks,
                "atomic_store_harness",
                &[ord, ord_path],
            );
            return (
                "atomic intrinsic store: reached after call",
                "library/core/src/intrinsics/mod.rs",
                line,
                col,
            );
        }
        if let Some(ord) = short.strip_prefix("check_atomic_load::") {
            let ord_path = kani_ordering_path(ord);
            let (line, col) =
                find_macro_call_loc(intr_src, intr_toks, "atomic_load_harness", &[ord, ord_path]);
            return (
                "atomic intrinsic load: reached after call",
                "library/core/src/intrinsics/mod.rs",
                line,
                col,
            );
        }
        if let Some(rest) = short.strip_prefix("check_atomic_cxchgweak::") {
            let (succ, fail_ord) = rest
                .split_once('_')
                .unwrap_or_else(|| fail(format!("bad cxchgweak harness name: {short}")));
            let _ = (kani_ordering_path(succ), kani_ordering_path(fail_ord));
            let (line, col) = find_macro_call_loc(
                intr_src,
                intr_toks,
                "atomic_cxchg_orders",
                &["check_atomic_cxchgweak", "atomic_cxchgweak_wrapper"],
            );
            return (
                "atomic intrinsic compare-exchange: reached after call",
                "library/core/src/intrinsics/mod.rs",
                line,
                col,
            );
        }
        if let Some(rest) = short.strip_prefix("check_atomic_cxchg::") {
            let (succ, fail_ord) = rest
                .split_once('_')
                .unwrap_or_else(|| fail(format!("bad cxchg harness name: {short}")));
            let _ = (kani_ordering_path(succ), kani_ordering_path(fail_ord));
            let (line, col) = find_macro_call_loc(
                intr_src,
                intr_toks,
                "atomic_cxchg_orders",
                &["check_atomic_cxchg", "atomic_cxchg_wrapper"],
            );
            return (
                "atomic intrinsic compare-exchange: reached after call",
                "library/core/src/intrinsics/mod.rs",
                line,
                col,
            );
        }
    }
    fail(format!(
        "unexpected Kani harness without post-call cover specification: {harness}"
    ));
}

fn cmd_check_kani_log(
    log_path: &Path,
    expected_path: &Path,
    atomic_rs: &Path,
    intrinsics_rs: &Path,
) {
    let atomic_src = read_text(atomic_rs);
    let intr_src = read_text(intrinsics_rs);
    let atomic_toks = lex_rust(&atomic_src);
    let intr_toks = lex_rust(&intr_src);

    let expected_set: BTreeSet<String> = read_text(expected_path)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(String::from)
        .collect();
    require(
        !expected_set.is_empty(),
        format!("empty expected harness list {}", expected_path.display()),
    );

    let expected_int_types: BTreeSet<String> = expected_set
        .iter()
        .filter_map(|h| h.strip_prefix("sync::atomic::verify::check_atomic_load::check_"))
        .filter(|t| *t != "ptr")
        .map(String::from)
        .collect();

    // Verify every harness macro is straight-line (zero branching/early return/unapproved macros)
    // with the atomic call unconditionally preceding the final kani::cover statement.
    verify_post_call_cover_in_source(
        &atomic_src,
        &atomic_toks,
        "macro",
        "from_ptr_harness",
        "$name",
        "from_ptr(ptr)",
        "integer from_ptr: reached after call",
        &[],
    );
    verify_post_call_cover_in_source(
        &atomic_src,
        &atomic_toks,
        "macro",
        "load_harness",
        "$name",
        "atomic_load::<",
        "atomic_load: reached after call",
        &[],
    );
    verify_post_call_cover_in_source(
        &atomic_src,
        &atomic_toks,
        "macro",
        "rmw_contract",
        "$method",
        "cell.$method(",
        "atomic operation returned",
        &[],
    );
    verify_post_call_cover_in_source(
        &atomic_src,
        &atomic_toks,
        "macro",
        "safe_load_store_harness",
        "load",
        "storage.load(",
        "safe atomic load: reached after call",
        &[],
    );
    verify_post_call_cover_in_source(
        &atomic_src,
        &atomic_toks,
        "macro",
        "safe_compare_exchange_harness",
        "compare_exchange",
        "storage.compare_exchange(",
        "safe atomic compare-exchange: reached after call",
        &[],
    );

    // Verify atomic.rs width dispatch matrices so no enabled integer width can be dropped.
    verify_atomic_rs_width_matrix_macro(
        &atomic_src,
        &atomic_toks,
        "for_atomic_load_store_ints",
        "target_has_atomic_load_store",
        &expected_int_types,
    );
    verify_atomic_rs_width_matrix_macro(
        &atomic_src,
        &atomic_toks,
        "for_atomic_ints",
        "target_has_atomic",
        &expected_int_types,
    );

    // Verify intrinsic width matrices, call helpers, exact 3-statement harness macros, and
    // compare-exchange ordering matrices so no enabled width, pointer call, wrapper, or ordering
    // can be silently omitted while still hitting the trailing cover.
    verify_atomic_width_matrix_macro(
        &intr_src,
        &intr_toks,
        "atomic_integer_load_store_types",
        "target_has_atomic_load_store",
        &expected_int_types,
    );
    verify_atomic_width_matrix_macro(
        &intr_src,
        &intr_toks,
        "atomic_integer_types",
        "target_has_atomic",
        &expected_int_types,
    );
    verify_intrinsic_call_macro(
        &intr_src,
        &intr_toks,
        "atomic_store_call",
        "atomic_store_wrapper::<$ty, { $ord }>(&raw mut dst, val)",
    );
    verify_intrinsic_call_macro(
        &intr_src,
        &intr_toks,
        "atomic_load_call",
        "atomic_load_wrapper::<$ty, { $ord }>(&raw const src)",
    );
    verify_intrinsic_call_macro(
        &intr_src,
        &intr_toks,
        "atomic_cxchg_call",
        "$wrapper::<$ty, { $succ }, { $fail }>(&raw mut dst, old, new)",
    );
    verify_intrinsic_harness_macro(
        &intr_src,
        &intr_toks,
        "atomic_store_harness",
        "atomic_integer_load_store_types",
        "atomic_integer_load_store_types!(atomic_store_call, $ord);",
        "target_has_atomic_load_store",
        "atomic_store_wrapper::<*mut u8, { $ord }>(&raw mut dst, val)",
        "atomic intrinsic store: reached after call",
    );
    verify_intrinsic_harness_macro(
        &intr_src,
        &intr_toks,
        "atomic_load_harness",
        "atomic_integer_load_store_types",
        "atomic_integer_load_store_types!(atomic_load_call, $ord);",
        "target_has_atomic_load_store",
        "atomic_load_wrapper::<*mut u8, { $ord }>(&raw const src)",
        "atomic intrinsic load: reached after call",
    );
    verify_intrinsic_harness_macro(
        &intr_src,
        &intr_toks,
        "atomic_cxchg_harness",
        "atomic_integer_types",
        "atomic_integer_types!(atomic_cxchg_call, $wrapper, $succ, $fail);",
        "target_has_atomic",
        "$wrapper::<*mut u8, { $succ }, { $fail }>(&raw mut dst, old, new)",
        "atomic intrinsic compare-exchange: reached after call",
    );
    verify_intrinsic_cxchg_order_macros(&intr_src, &intr_toks);

    // Precompute exact expected (desc, file, line, col) for every non-panicking harness.
    let mut specs: HashMap<String, (&'static str, &'static str, usize, usize)> = HashMap::new();
    for h in &expected_set {
        if !h.contains("_panics_on_") {
            specs.insert(
                h.clone(),
                expected_kani_cover(h, &atomic_src, &atomic_toks, &intr_src, &intr_toks),
            );
        }
    }

    let log = read_text(log_path);
    let mut actual_set: BTreeSet<String> = BTreeSet::new();
    let mut cur_harness: Option<String> = None;
    let mut cur_ok = false;
    let mut cur_cov_ok = false;

    let mut in_cov = false;
    let mut st_ok = false;
    let mut desc_ok = false;
    let mut loc_ok = false;

    let flush_check = |in_cov: &mut bool,
                       st_ok: &mut bool,
                       desc_ok: &mut bool,
                       loc_ok: &mut bool,
                       cur_cov_ok: &mut bool| {
        if *in_cov && *st_ok && *desc_ok && *loc_ok {
            *cur_cov_ok = true;
        }
        *in_cov = false;
        *st_ok = false;
        *desc_ok = false;
        *loc_ok = false;
    };

    let flush_harness = |cur_harness: &mut Option<String>,
                         cur_ok: &mut bool,
                         cur_cov_ok: &mut bool,
                         actual_set: &mut BTreeSet<String>| {
        if let Some(h) = cur_harness.take() {
            require(*cur_ok, format!("Kani harness failed: {h}"));
            if !h.contains("_panics_on_") {
                require(*cur_cov_ok, format!("MISSING POST-CALL COVER {h}"));
            }
            require(
                actual_set.insert(h.clone()),
                format!("duplicate Kani harness in log: {h}"),
            );
            *cur_ok = false;
            *cur_cov_ok = false;
        }
    };

    for raw in log.lines() {
        let line = raw.trim_end_matches('\r');
        if let Some(rest) = line
            .strip_prefix("Checking harness ")
            .and_then(|s| s.strip_suffix("..."))
        {
            flush_check(
                &mut in_cov,
                &mut st_ok,
                &mut desc_ok,
                &mut loc_ok,
                &mut cur_cov_ok,
            );
            flush_harness(
                &mut cur_harness,
                &mut cur_ok,
                &mut cur_cov_ok,
                &mut actual_set,
            );
            cur_harness = Some(rest.to_string());
            continue;
        }
        if let Some(rest) = line.strip_prefix("Check ") {
            flush_check(
                &mut in_cov,
                &mut st_ok,
                &mut desc_ok,
                &mut loc_ok,
                &mut cur_cov_ok,
            );
            if let Some((num, check_id)) = rest.split_once(": ") {
                if is_digits(num) {
                    if let Some(h) = cur_harness.as_deref() {
                        if let Some(cov_idx) = check_id.strip_prefix(&format!("{h}.cover.")) {
                            if is_digits(cov_idx) {
                                in_cov = true;
                            }
                        }
                    }
                }
            }
            continue;
        }
        if in_cov {
            let trimmed = line.trim();
            if trimmed == "- Status: SATISFIED" {
                st_ok = true;
                continue;
            }
            if let Some(h) = cur_harness.as_deref() {
                if let Some(&(exp_desc, exp_file, exp_line, exp_col)) = specs.get(h) {
                    if trimmed == format!("- Description: \"{exp_desc}\"") {
                        desc_ok = true;
                        continue;
                    }
                    if let Some(loc_rest) = trimmed.strip_prefix("- Location: ") {
                        if let Some((span, fn_name)) = loc_rest.split_once(" in function ") {
                            let parts: Vec<&str> = span.split(':').collect();
                            if parts.len() == 3
                                && parts[0] == exp_file
                                && parts[1].parse::<usize>().ok() == Some(exp_line)
                                && parts[2].parse::<usize>().ok() == Some(exp_col)
                                && fn_name == h
                            {
                                loc_ok = true;
                            }
                        }
                        continue;
                    }
                }
            }
        }
        if line.contains("VERIFICATION:- SUCCESSFUL") {
            cur_ok = true;
        }
    }
    flush_check(
        &mut in_cov,
        &mut st_ok,
        &mut desc_ok,
        &mut loc_ok,
        &mut cur_cov_ok,
    );
    flush_harness(
        &mut cur_harness,
        &mut cur_ok,
        &mut cur_cov_ok,
        &mut actual_set,
    );

    if actual_set != expected_set {
        let missing: Vec<&String> = expected_set.difference(&actual_set).collect();
        let extra: Vec<&String> = actual_set.difference(&expected_set).collect();
        fail(format!(
            "Kani harness set mismatch (missing {:?}, extra {:?})",
            missing, extra
        ));
    }
    println!(
        "PASS Kani log ({} harnesses, {} post-call covers verified)",
        actual_set.len(),
        specs.len()
    );
}

fn cmd_replace(file: &Path) {
    let old = env::var("CH7_OLD").unwrap_or_else(|_| fail("missing CH7_OLD env"));
    let new = env::var("CH7_NEW").unwrap_or_else(|_| fail("missing CH7_NEW env"));
    let text = read_text(file);
    let count = text.matches(&old).count();
    require(
        count == 1,
        format!(
            "expected 1 occurrence of {:?} in {}, found {count}",
            old,
            file.display()
        ),
    );
    fs::write(file, text.replacen(&old, &new, 1))
        .unwrap_or_else(|e| fail(format!("write {}: {e}", file.display())));
}

fn cmd_edge_check(
    scope_file: &Path,
    caller: &str,
    callee: &str,
    order_filter: &str,
    expected: usize,
) {
    let calls = parse_edges(&read_text(scope_file));
    let list = calls.get(&(caller.to_string(), callee.to_string()));
    let count = if order_filter == "-" {
        list.map_or(0, Vec::len)
    } else {
        let want: Vec<String> = order_filter.split('/').map(String::from).collect();
        list.into_iter()
            .flatten()
            .filter(|e| extract_atomic_orderings(e) == want)
            .count()
    };
    require(
        count == expected,
        format!(
            "edge count mismatch for {caller} -> {callee} ({order_filter}): got {count}, expected {expected}"
        ),
    );
}

fn cmd_check_line_diag(log_file: &Path, path_prefix: &str, line_num: usize, kind: &str) {
    let text = read_text(log_file);
    let needle = format!("{path_prefix}({line_num},");
    let matched = text.lines().any(|l| {
        if let Some(after) = l.find(&needle).map(|i| &l[i + needle.len()..]) {
            if let Some((_, rest)) = after.split_once("): ") {
                return match kind {
                    "error" => rest.starts_with("error: Assertion"),
                    "any" => rest.starts_with("error:") || rest.starts_with("note:"),
                    _ => false,
                };
            }
        }
        false
    });
    require(
        matched,
        format!("missing diagnostic at {path_prefix}({line_num},...) ({kind})"),
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        fail("usage: check_mir <subcommand> ...");
    }
    match args[1].as_str() {
        "patch-audit" => {
            require(
                args.len() == 4,
                "usage: patch-audit <patch> <trusted-base-md>",
            );
            cmd_patch_audit(Path::new(&args[2]), Path::new(&args[3]));
        }
        "mir" => {
            require(
                args.len() == 5,
                "usage: mir <mir-dir> <target> <owners-out>",
            );
            cmd_mir(Path::new(&args[2]), &args[3], Path::new(&args[4]));
        }
        "routes" => {
            require(
                args.len() == 4 || args.len() == 6,
                "usage: routes <mir-dir> <manifest> [helper ordering]",
            );
            let mut cases = parse_tsv(Path::new(&args[3]));
            if args.len() == 6 {
                cases.retain(|r| r["unsafe_helper"] == args[4] && r["ordering"] == args[5]);
                require(cases.len() == 1, "filtered route case must be unique");
            }
            check_routes(Path::new(&args[2]), &cases);
        }
        "inventory" => {
            require(
                args.len() == 8,
                "usage: inventory <target> <mir-dir> <owners> <records-dir> <pkg-dir> <book-md>",
            );
            cmd_inventory(
                &args[2],
                Path::new(&args[3]),
                Path::new(&args[4]),
                Path::new(&args[5]),
                Path::new(&args[6]),
                Path::new(&args[7]),
            );
        }
        "thread-spec" => {
            require(
                args.len() == 8 || args.len() == 9,
                "usage: thread-spec <family> <src-dir> <owners> <scope> <pointer-shape> <witness-mir-dir> [prod-mir-dir]",
            );
            cmd_thread_spec(
                &args[2],
                Path::new(&args[3]),
                Path::new(&args[4]),
                Path::new(&args[5]),
                Path::new(&args[6]),
                Path::new(&args[7]),
                args.get(8).map(Path::new),
            );
        }
        "check-ir" => {
            require(
                args.len() >= 4,
                "usage: check-ir <ll-file> <wrapper:callee>...",
            );
            cmd_check_ir(Path::new(&args[2]), &args[3..]);
        }
        "check-kani-log" => {
            require(
                args.len() == 6,
                "usage: check-kani-log <log> <expected-txt> <atomic-rs> <intrinsics-rs>",
            );
            cmd_check_kani_log(
                Path::new(&args[2]),
                Path::new(&args[3]),
                Path::new(&args[4]),
                Path::new(&args[5]),
            );
        }
        "check-public-order" => {
            require(
                args.len() == 7,
                "usage: check-public-order <mir-dir> <owner> <scalar> <method> <helper>",
            );
            check_public_ordering_forwarding(
                Path::new(&args[2]),
                &args[3],
                &args[4],
                &args[5],
                &args[6],
            );
        }
        "check-manifest" => {
            require(args.len() == 4, "usage: check-manifest <pkg-dir> <book-md>");
            validate_manifest_entries(Path::new(&args[2]), Path::new(&args[3]));
        }
        "replace" => {
            require(
                args.len() == 3,
                "usage: replace <file> (with CH7_OLD / CH7_NEW env)",
            );
            cmd_replace(Path::new(&args[2]));
        }
        "edge-check" => {
            require(
                args.len() == 7,
                "usage: edge-check <scope> <caller> <callee> <order-or-dash> <expected>",
            );
            let expected: usize = args[6]
                .parse()
                .unwrap_or_else(|_| fail("bad expected count"));
            cmd_edge_check(Path::new(&args[2]), &args[3], &args[4], &args[5], expected);
        }
        "check-line-diag" => {
            require(
                args.len() == 6,
                "usage: check-line-diag <log> <path> <line> <error|any>",
            );
            let line_num: usize = args[4].parse().unwrap_or_else(|_| fail("bad line num"));
            cmd_check_line_diag(Path::new(&args[2]), &args[3], line_num, &args[5]);
        }
        other => fail(format!("unknown subcommand: {other}")),
    }
}
