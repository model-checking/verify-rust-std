# Splits a Rust source file into rustc's tokens, one per output line: KIND <tab> TEXT <tab> LINE. Run with LC_ALL=C (bytes) and
# -v bytes=<the file's size>; it stops with exit 2 unless it read exactly that many bytes (so the file must end with a line feed).
# verify.sh refuses a file with a NUL or another control byte than tab, line feed and carriage return before it gets here.
#
# KIND: I identifier or keyword (a raw identifier keeps its r#), N number, S string, character or byte literal (with its prefix
# and suffix), L lifetime or label, D delimiter ( ) [ ] { }, Pj / Pa another punctuation character that is / is not followed at
# once by another one (so `->` and `- >`, or `..` and `. .`, differ), C doc comment (`///`, `//!`, `/** */`, `/*! */`: rustc
# makes these attributes), K any other comment. Ghost text, `//@ ...` and `/*@ ... @*/`, is a K comment: for rustc it is a
# comment, and nothing in it is compiled. Block comments nest, as in rustc, so `/*@ ... /* @*/ code */` is one comment, and code
# after the `*/` of a comment on the same line, or before its `/*`, is code.
#
# Text is the token's exact text, with `%`, tab, line feed and carriage return written %25, %09, %0A, %0D. Whitespace between
# tokens is not printed; each place where it was is a token boundary that the output keeps (two identifiers are two lines, `1 .0`
# is not `1.0`). So two files whose output agrees in KIND and TEXT, leaving out K lines, are the same token stream for rustc.
# Anything this does not know (a stray quote, an unclosed comment or literal) is printed as its own token, or stops with exit 2,
# so that a comparison fails rather than passes.
BEGIN { for (k = 1; k < 256; k++) ord[sprintf("%c", k)] = k; src = "" }
{ src = src $0 "\n" }
function enc(t) { gsub(/%/, "%25", t); gsub(/\t/, "%09", t); gsub(/\n/, "%0A", t); gsub(/\r/, "%0D", t); return t }
function out(kind, from, to) { printf "%s\t%s\t%d\n", kind, enc(substr(src, from, to - from)), line0 }
function ch(p) { return substr(src, p, 1) }
function isid0(c) { return c ~ /^[A-Za-z_]$/ || (c != "" && ord[c] >= 128) }
function isid(c) { return c ~ /^[A-Za-z0-9_]$/ || (c != "" && ord[c] >= 128) }
function isdig(c) { return c ~ /^[0-9]$/ }
function isdelim(c) { return c == "(" || c == ")" || c == "[" || c == "]" || c == "{" || c == "}" }
function ispunct(c) { return c != "" && !isdelim(c) && c !~ /^[A-Za-z0-9_ \t\n\r\f\v"']$/ && ord[c] < 128 }
function bad(msg) { printf "rust-tokens: line %d: %s\n", line0, msg > "/dev/stderr"; failed = 1; exit 2 }
# Moves p past a quoted literal whose opening quote q is at p; backslash escapes. Returns the position after the closing quote.
function quoted(p, q,   c) {
  p++
  while (1) {
    c = ch(p)
    if (c == "") bad("literal not closed")
    if (c == "\\") { p += 2; continue }
    p++
    if (c == q) return p
  }
}
function suffix(p) { while (isid(ch(p))) p++; return p }
function lines(from, to,   t) { t = substr(src, from, to - from); return gsub(/\n/, "", t) }
END {
  if (failed) exit 2
  # -v bytes=N: the file's size (wc -c). An awk that drops bytes (macOS awk stops a record at a NUL) must not go unnoticed.
  n = length(src); line0 = 0
  if (bytes == "" || n != bytes + 0) bad("read " n " bytes, the file has " bytes)
  i = 1; line = 1
  while (i <= n) {
    c = ch(i); line0 = line
    if (c ~ /^[ \t\n\r\f\v]$/) { if (c == "\n") line++; i++; continue }
    c2 = substr(src, i, 2)
    if (c2 == "//") {
      j = i; while (j <= n && ch(j) != "\n") j++
      c3 = ch(i + 2); c4 = ch(i + 3)
      out(((c3 == "/" && c4 != "/") || c3 == "!") ? "C" : "K", i, j); i = j; continue
    }
    if (c2 == "/*") {
      c3 = ch(i + 2); c4 = ch(i + 3)
      doc = (c3 == "*" && c4 != "*" && c4 != "/") || c3 == "!"
      j = i + 2; depth = 1
      while (depth > 0) {
        if (j > n) bad("block comment not closed")
        d2 = substr(src, j, 2)
        if (d2 == "/*") { depth++; j += 2 } else if (d2 == "*/") { depth--; j += 2 } else j++
      }
      out(doc ? "C" : "K", i, j); line += lines(i, j); i = j; continue
    }
    if (c == "\"") { j = suffix(quoted(i, "\"")); out("S", i, j); line += lines(i, j); i = j; continue }
    if (c == "'") {
      c1 = ch(i + 1)
      if (c1 == "\\") { j = suffix(quoted(i, "'")); out("S", i, j); i = j; continue }
      b = ord[c1]; w = (b < 128) ? 1 : (b >= 240) ? 4 : (b >= 224) ? 3 : 2
      if (c1 != "" && c1 != "\n" && c1 != "'" && ch(i + 1 + w) == "'") { j = suffix(i + 2 + w); out("S", i, j); i = j; continue }
      if (isid0(c1)) { j = i + 1; while (isid(ch(j))) j++; out("L", i, j); i = j; continue }
      out("Pa", i, i + 1); i++; continue
    }
    if (isid0(c)) {
      j = i; while (isid(ch(j))) j++
      id = substr(src, i, j - i); nx = ch(j)
      if ((id == "r" || id == "br" || id == "cr") && (nx == "\"" || nx == "#")) {
        h = 0; while (ch(j + h) == "#") h++
        if (ch(j + h) == "\"") {
          close_ = "\""; for (k = 0; k < h; k++) close_ = close_ "#"
          k = j + h + 1
          while (substr(src, k, h + 1) != close_) { if (k > n) bad("raw string not closed"); k++ }
          k = suffix(k + h + 1); out("S", i, k); line += lines(i, k); i = k; continue
        }
        if (id == "r" && h == 1 && isid0(ch(j + 1))) { k = j + 1; while (isid(ch(k))) k++; out("I", i, k); i = k; continue }
      }
      if ((id == "b" || id == "c") && nx == "\"") { k = suffix(quoted(j, "\"")); out("S", i, k); line += lines(i, k); i = k; continue }
      if (id == "b" && nx == "'") { k = suffix(quoted(j, "'")); out("S", i, k); i = k; continue }
      out("I", i, j); i = j; continue
    }
    if (isdig(c)) {
      j = i; hex = (substr(src, i, 2) ~ /^0[xX]$/)
      while (1) {
        d = ch(j)
        if (isid(d)) { j++; if (!hex && (d == "e" || d == "E") && (ch(j) == "+" || ch(j) == "-") && isdig(ch(j + 1))) j++; continue }
        if (d == "." && !dot && !hex) {
          if (isdig(ch(j + 1))) { dot = 1; j++; continue }
          if (ch(j + 1) != "." && !isid0(ch(j + 1))) { j++ }
        }
        break
      }
      dot = 0; out("N", i, j); i = j; continue
    }
    if (isdelim(c)) { out("D", i, i + 1); i++; continue }
    nx = ch(i + 1); nn = substr(src, i + 1, 2)
    out((ispunct(nx) && nn != "//" && nn != "/*") ? "Pj" : "Pa", i, i + 1); i++
  }
}
