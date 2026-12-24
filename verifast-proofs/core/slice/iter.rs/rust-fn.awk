# Reads the output of rust-tokens.awk and finds the item `fn NAME` by its place in the token stream, not by a text match. Comments
# (K) are never code, so a `fn NAME` in a comment, in ghost text or in a string is not an item.
#   -v name=NAME   the function's name
#   -v outer=...   the blocks the function must be directly inside, outermost first, each written as its code tokens before
#                  its `{` (attributes left out) joined by spaces, and the blocks separated by `|`. Example: "mod slice|impl < T > [ T ]".
#   -v mode=code      prints, as KIND <tab> TEXT, the code tokens of the item: from its first attribute (doc comments before
#                     the first attribute left out) to the `}` that ends its body (or the `;` of a declaration without a body).
#   -v mode=contract  prints the TEXT of the comments between the end of the signature and the body's `{` (or, for a
#                     declaration, the comments that follow its `;` up to the next code token): the VeriFast contract.
#   -v mode=all       prints, as KIND <tab> TEXT, every code token of the file (all but K).
# Stops with exit 1 and a message unless `fn NAME` occurs exactly once among the code tokens, directly inside `outer`.
BEGIN { FS = "\t" }
{ kind[NR] = $1; text[NR] = $2; ln[NR] = $3 }
function die(m) { print "rust-fn: " m > "/dev/stderr"; failed = 1; exit 1 }
END {
  if (failed) exit 1
  if (mode == "all") { for (i = 1; i <= NR; i++) if (kind[i] != "K") print kind[i] "\t" text[i]; exit 0 }
  # Forward pass: a stack of the open `{` with their headers, and the place of each `fn NAME`.
  sp = 0; hdr = ""; att = 0; found = 0
  for (i = 1; i <= NR; i++) {
    k = kind[i]; t = text[i]
    if (k == "K" || k == "C") continue
    if (att > 0) {                                  # inside an attribute #[...] or #![...]
      if (k == "D" && (t == "[" || t == "(" || t == "{")) att++
      else if (k == "D" && (t == "]" || t == ")" || t == "}")) att--
      continue
    }
    if (k ~ /^P/ && t == "#") {
      j = i + 1; if (kind[j] ~ /^P/ && text[j] == "!") j++
      if (kind[j] == "D" && text[j] == "[") { att = 1; i = j; continue }
    }
    if (k == "I" && t == "fn" && kind[i + 1] == "I" && text[i + 1] == name) {
      found++; at = i; path = ""
      for (s = 1; s <= sp; s++) path = path (s > 1 ? "|" : "") stackhdr[s]
      atpath = path
    }
    if (k == "D" && t == "{") { stackhdr[++sp] = hdr; hdr = ""; continue }
    if (k == "D" && t == "}") { if (sp == 0) die("unbalanced braces"); sp--; hdr = ""; continue }
    if (k ~ /^P/ && t == ";" && pd == 0) { hdr = ""; continue }
    if (k == "D" && (t == "(" || t == "[")) pd++
    if (k == "D" && (t == ")" || t == "]")) pd--
    hdr = hdr (hdr == "" ? "" : " ") t
  }
  if (sp != 0) die("unbalanced braces")
  if (found != 1) die("`fn " name "` occurs " found " times as code (it must be once)")
  if (atpath != outer) die("`fn " name "` is inside `" atpath "`, not `" outer "`")
  # The start of the item: back from `fn` to the end of the previous item (`;`, `{` or `}` outside brackets).
  d = 0
  for (s = at - 1; s >= 1; s--) {
    if (kind[s] == "K") continue
    if (kind[s] == "D" && (text[s] == "]" || text[s] == ")")) d++
    else if (kind[s] == "D" && (text[s] == "[" || text[s] == "(")) d--
    else if (d == 0 && ((kind[s] == "D" && (text[s] == "{" || text[s] == "}")) || (kind[s] ~ /^P/ && text[s] == ";"))) break
  }
  start = s + 1
  while (start < at && (kind[start] == "C" || kind[start] == "K")) start++
  # The end of the signature: the first `{` or `;` outside brackets after `fn`.
  d = 0
  for (e = at; e <= NR; e++) {
    if (kind[e] == "K" || kind[e] == "C") continue
    if (kind[e] == "D" && (text[e] == "(" || text[e] == "[")) d++
    else if (kind[e] == "D" && (text[e] == ")" || text[e] == "]")) d--
    else if (d == 0 && ((kind[e] == "D" && text[e] == "{") || (kind[e] ~ /^P/ && text[e] == ";"))) break
  }
  if (e > NR) die("no body or `;` after `fn " name "`")
  if (text[e] == "{") {
    sigend = e
    d = 0
    for (f = e; f <= NR; f++) {
      if (kind[f] != "D") continue
      if (text[f] == "{" || text[f] == "(" || text[f] == "[") d++
      else d--
      if (d == 0) break
    }
    if (f > NR) die("the body of `fn " name "` is not closed")
  } else {
    f = e
    for (sigend = e + 1; sigend <= NR && kind[sigend] == "K"; sigend++) ;
  }
  if (mode == "code") { for (i = start; i <= f; i++) if (kind[i] != "K") print kind[i] "\t" text[i]; exit 0 }
  if (mode == "contract") {
    if (text[e] == "{") { from = e - 1; while (from > at && kind[from] == "K") from--; from++; to = e - 1 }
    else { from = e + 1; to = sigend - 1 }
    for (i = from; i <= to; i++) { if (kind[i] != "K") die("code inside the contract of `fn " name "`"); print text[i] }
    exit 0
  }
  die("unknown mode " mode)
}
