set -e

# The checks on panic (unwind) paths: VeriFast without -ignore_unwind_paths (README.md, "Panics"). verify.sh calls this
# with RUSTC_ARGS set. VeriFast stops at the first error, and some functions of the file cannot be checked without that
# option, so each function is checked by itself (-focus), and must give the number of statements that is written here: a
# function that loses its contract is skipped without a message, but then the number is another.

OUT=$(mktemp)
trap 'rm -f "$OUT"' EXIT
TOTAL=0

# The line of the first `fn $3` after the line that starts with $2, in file $1.
fn_line() {
  awk -v header="$2" -v f="$3" 'index($0, header) == 1 { seen = 1 } seen && $0 ~ ("fn " f "[<(]") { print NR; exit }' "$1"
}

# check <folder> <file> <start of the line of the impl, trait or macro> <fn> <number of statements>
check() {
  local line
  line=$(fn_line "$1/$2" "$3" "$4")
  [ -n "$line" ] || { echo "::error::Not found: $3: $4"; exit 1; }
  verifast -rustc_args "$RUSTC_ARGS -C panic=unwind -C overflow-checks=on" -skip_specless_fns -allow_assume -allow_dead_code \
    -focus "$1/$2:$line" "$1/lib.rs" > "$OUT" 2>&1 || { cat "$OUT"; echo "::error::$1: $3: $4"; exit 1; }
  grep -q "^0 errors found ($5 statements verified)" "$OUT" || { grep 'errors found' "$OUT"; echo "::error::$1: $3: $4: expected $5 statements"; exit 1; }
  echo "ok: $1: $3: $4 ($5 statements)"
  TOTAL=$((TOTAL + $5))
}

P=str/pattern.rs

echo "== 1. The library's code"
check verified $P "pub unsafe trait Searcher<'a>" next 1
check verified $P "pub unsafe trait Searcher<'a>" next_match 30
check verified $P "pub unsafe trait Searcher<'a>" next_reject 30
check verified $P "pub unsafe trait ReverseSearcher<'a>" next_back 1
check verified $P "pub unsafe trait ReverseSearcher<'a>" next_match_back 30
check verified $P "pub unsafe trait ReverseSearcher<'a>" next_reject_back 30
check verified $P "impl CharSearcher<'_>" utf8_size 12
check verified $P "unsafe impl<'a> Searcher<'a> for CharSearcher<'a>" next 78
check verified $P "unsafe impl<'a> ReverseSearcher<'a> for CharSearcher<'a>" next_back 76
check verified $P "unsafe impl Pattern for char" into_searcher 37
check verified $P "impl<F> MultiCharEq for F" matches 12
check verified $P "unsafe impl<C: MultiCharEq> Pattern for MultiCharEqPattern<C>" into_searcher 24

echo "== 2. Code that runs the user's pattern, in the copy where the search methods are unsafe fns"
check verified-unwind $P "unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C>" next 93
check verified-unwind $P "unsafe impl<'a, C: MultiCharEq> ReverseSearcher<'a> for MultiCharEqSearcher<'a, C>" next_back 94
for f in next_match next_reject next_match_back next_reject_back; do
  check verified-unwind $P "macro_rules! searcher_methods {" $f 26
done
check verified-unwind $P "macro_rules! array_next {" next 25
check verified-unwind $P "macro_rules! array_next_back {" next_back 25
check verified-unwind $P "macro_rules! array_ref_next {" next 25
check verified-unwind $P "macro_rules! array_ref_next_back {" next_back 25
check verified-unwind $P "unsafe impl<'a, 'b> Searcher<'a> for CharSliceSearcher<'a, 'b>" next 24
check verified-unwind $P "unsafe impl<'a, 'b> ReverseSearcher<'a> for CharSliceSearcher<'a, 'b>" next_back 24
check verified-unwind $P "unsafe impl<'a, F> Searcher<'a> for CharPredicateSearcher<'a, F>" next 25
check verified-unwind $P "unsafe impl<'a, F> ReverseSearcher<'a> for CharPredicateSearcher<'a, F>" next_back 25

# `into_searcher` of the wrappers runs no user code. It is checked here, and not in 1, because only an unsafe fn can have this contract.
check verified-unwind $P "macro_rules! array_into_searcher {" into_searcher 19
check verified-unwind $P "macro_rules! array_ref_into_searcher {" into_searcher 19
check verified-unwind $P "unsafe impl<'b> Pattern for &'b [char] {" into_searcher 18
check verified-unwind $P "unsafe impl<F> Pattern for F" into_searcher 19

echo "== 3. A client that goes on after a panic"
for f in first again drop_it; do
  check verified-unwind client.rs "//" $f 9
done

echo "== 4. Only the user's code can panic"
# verified-calm/ is verified/ with every `on_unwind_ens` changed to `false`, so also that of `MultiCharEq::matches`.
# Checked is that then no searcher function panics. `matches` itself is not checked here: that it does not panic is what
# is supposed.
no_unwind_clause() { perl -0pe 's/on_unwind_ens [^;]*;[^\n]*/on_unwind_ens;/g' "$1"; }
diff <(no_unwind_clause verified/$P) <(no_unwind_clause verified-calm/$P)
[ "$(grep -c 'on_unwind_ens [^f]' verified-calm/$P)" = 0 ]
check verified-calm $P "pub unsafe trait Searcher<'a>" next_match 30
check verified-calm $P "pub unsafe trait Searcher<'a>" next_reject 30
check verified-calm $P "pub unsafe trait ReverseSearcher<'a>" next_match_back 30
check verified-calm $P "pub unsafe trait ReverseSearcher<'a>" next_reject_back 30
check verified-calm $P "unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C>" next 90
check verified-calm $P "unsafe impl<'a, C: MultiCharEq> ReverseSearcher<'a> for MultiCharEqSearcher<'a, C>" next_back 91
for f in next next_match next_reject next_back next_match_back next_reject_back; do
  check verified-calm $P "macro_rules! searcher_methods {" $f 18
done

echo "$TOTAL statements verified without -ignore_unwind_paths"
