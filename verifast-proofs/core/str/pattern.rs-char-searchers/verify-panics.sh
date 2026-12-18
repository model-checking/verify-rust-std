set -e

# The VeriFast runs. The paths after a panic are checked too, except for eight functions (README.md, "Panics"), and so each
# declaration has a run of its own (-focus). verify.sh calls this with RUSTC_ARGS and STATEMENTS set. The number of statements
# must be the one expected: a function that loses its contract is skipped without a message, but then the number is another.

OUT=$(mktemp)
trap 'rm -f "$OUT"' EXIT
TOTAL=0

# The line of the first `fn $3` after the line that starts with $2, in file $1.
fn_line() {
  awk -v header="$2" -v f="$3" 'index($0, header) == 1 { seen = 1 } seen && $0 ~ ("fn " f "[<(]") { print NR; exit }' "$1"
}

# run <file>:<line> <crate> [<option>]: VeriFast on the one declaration at that line
run() {
  verifast -rustc_args "$RUSTC_ARGS -C panic=unwind -C overflow-checks=on" -skip_specless_fns -allow_assume -allow_dead_code \
    $3 -focus "$1" "$2" > "$OUT" 2>&1
}

# check <folder> <file> <start of the line of the impl, trait or macro> <fn> <number of statements>
check() {
  local line
  line=$(fn_line "$1/$2" "$3" "$4")
  [ -n "$line" ] || { echo "::error::Not found: $3: $4"; exit 1; }
  run "$1/$2:$line" "$1/lib.rs" || { cat "$OUT"; echo "::error::$1: $3: $4"; exit 1; }
  grep -q "^0 errors found ($5 statements verified)" "$OUT" || { grep 'errors found' "$OUT"; echo "::error::$1: $3: $4: expected $5 statements"; exit 1; }
  echo "ok: $1: $3: $4 ($5 statements)"
  TOTAL=$((TOTAL + $5))
}

P=str/pattern.rs

echo "== 1. The library's code: every declaration of the file"
# The only functions whose paths after a panic are not checked here, but in 2. They run the user's pattern.
EIGHT=$(
  fn_line verified/$P "unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C>" next
  fn_line verified/$P "unsafe impl<'a, C: MultiCharEq> ReverseSearcher<'a> for MultiCharEqSearcher<'a, C>" next_back
  for f in next next_match next_reject next_back next_match_back next_reject_back; do
    fn_line verified/$P "macro_rules! searcher_methods {" $f
  done
)
[ "$(echo "$EIGHT" | sort -u | wc -l)" -eq 8 ]
SUM=0
SKIPPED_PANICS=0
for at in $(grep -nE '^ *((pub|unsafe|const) )*(lem|lem_auto|fn|struct|enum|union|trait|impl)\b' verified/lib.rs verified/str/mod.rs verified/$P | cut -d: -f1,2); do
  skip_panics=
  if [ "${at%:*}" = verified/$P ] && echo "$EIGHT" | grep -qx "${at##*:}"; then
    skip_panics=-ignore_unwind_paths
    SKIPPED_PANICS=$((SKIPPED_PANICS + 1))
  fi
  run "$at" verified/lib.rs $skip_panics || { cat "$OUT"; echo "::error::$at"; exit 1; }
  n=$(sed -n 's/^0 errors found (\([0-9]*\) statements verified).*/\1/p' "$OUT")
  [ -n "$n" ] || { cat "$OUT"; echo "::error::$at: no result"; exit 1; }
  SUM=$((SUM + n))
  # Every run lists the trait methods that it skipped for want of a contract. None of them may belong to a searcher of Challenge
  # 20, except the one that prints a CharPredicateSearcher. Only that name is taken out: the same line can have others.
  grep -q '^WARNING: 4 UNCHECKED implementations' "$OUT" || { cat "$OUT"; echo "::error::$at: no list of skipped methods"; exit 1; }
  if grep -E 'skipped|UNCHECKED' "$OUT" | sed "s/<str::pattern::CharPredicateSearcher<'_, F> as core::fmt::Debug>::fmt//g" | grep -E 'CharSearcher|MultiCharEqSearcher|CharArraySearcher|CharArrayRefSearcher|CharSliceSearcher|CharPredicateSearcher'; then
    echo "::error::A searcher method of Challenge 20 was skipped."
    exit 1
  fi
done
[ "$SKIPPED_PANICS" -eq 8 ]
[ "$SUM" -eq "$STATEMENTS" ] || { echo "::error::verified: $SUM statements, expected $STATEMENTS"; exit 1; }
echo "ok: verified ($SUM statements)"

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

# `matches` of `[char; N]`: it has an `on_unwind` block, which VeriFast refuses in a file that is also checked with $skip_panics (1).
check verified-unwind $P "impl<const N: usize> MultiCharEq for [char; N] {" matches 50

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
# verified-calm/ is verified/ with every `on_unwind_ens` of the char searchers changed to `false`, so also that of
# `MultiCharEq::matches`. Checked is that then no searcher function panics. `matches` itself is not checked here: that it does
# not panic is what is supposed.
no_unwind_clause() { perl -0pe 's/on_unwind_ens [^;]*;[^\n]*/on_unwind_ens;/g' "$1"; }
diff <(no_unwind_clause verified/$P) <(no_unwind_clause verified-calm/$P)
CALM=$(sed '/^pub struct StrSearcher/,$d' verified-calm/$P | grep -E '^[ 	]*(//@ )?on_unwind_ens( |$)')
if [ "$(echo "$CALM" | wc -l)" -ne 23 ] || echo "$CALM" | grep -v 'on_unwind_ens false;'; then
  echo "::error::verified-calm: a function of the char searchers may panic."
  exit 1
fi
check verified-calm $P "pub unsafe trait Searcher<'a>" next_match 30
check verified-calm $P "pub unsafe trait Searcher<'a>" next_reject 30
check verified-calm $P "pub unsafe trait ReverseSearcher<'a>" next_match_back 30
check verified-calm $P "pub unsafe trait ReverseSearcher<'a>" next_reject_back 30
check verified-calm $P "unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C>" next 90
check verified-calm $P "unsafe impl<'a, C: MultiCharEq> ReverseSearcher<'a> for MultiCharEqSearcher<'a, C>" next_back 91
for f in next next_match next_reject next_back next_match_back next_reject_back; do
  check verified-calm $P "macro_rules! searcher_methods {" $f 18
done

echo "ok: the copies ($TOTAL statements)"
