set -e -x

export VFVERSION=26.10

# This proof needs VeriFast changes that are not yet in a released VeriFast (see README.md), so it is not yet
# called from check-verifast-proofs.sh. Put the `bin` directory of the VeriFast named in README.md on the PATH.
#
# The proof is for aarch64 without NEON. On another host, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the VeriFast Rust toolchain.
# With DEBUG_ASSERTIONS=off, the code is checked as it is compiled without debug assertions.
RUSTC_ARGS="--edition 2021 -C target-feature=-neon${VFTARGET:+ --target $VFTARGET}${DEBUG_ASSERTIONS:+ -C debug-assertions=$DEBUG_ASSERTIONS}"

# The number of verified statements. A function that loses its contract is skipped without a message, but then fewer
# statements are verified. If the proof changes, update these numbers and the ones in README.md.
STATEMENTS=2414
[ "$DEBUG_ASSERTIONS" != off ] || STATEMENTS=2410

HERE=$PWD
OUT=$(mktemp)
WORK=$(mktemp -d)
trap 'rm -rf "$OUT" "$WORK"' EXIT

# VeriFast runs once for each declaration (-focus), because the flags are not the same for all of them: paths after a
# panic are checked everywhere, except in the four search methods of StrSearcher (README.md, "Panics"). The runs are
# made on a copy, to which the client is added.
cp -R verified upcast_rule.rsspec "$WORK"
cp client/after_panic.rs "$WORK/verified/after_panic.rs"
echo 'mod after_panic;' >> "$WORK/verified/lib.rs"
cd "$WORK"
mkdir logs
grep -nE '^ *((pub|unsafe|const) )*(lem|lem_auto|fn|struct|enum|union|trait|impl)\b' verified/lib.rs verified/str/pattern.rs verified/after_panic.rs | cut -d: -f1,2 > all.txt
awk '/^(unsafe )?impl/ { s = /for StrSearcher</ }
     s && /^    fn (next|next_back|next_match|next_match_back)\(&mut self\)/ { print FILENAME ":" NR }' verified/str/pattern.rs > ignore-unwind.txt
[ "$(wc -l < ignore-unwind.txt)" -eq 4 ]
grep -vxFf ignore-unwind.txt all.txt > unwind.txt

cat > one.sh <<'EOF'
# one.sh RUSTC_ARGS FILE:LINE [FLAG]
rustc_args=$1; at=$2; shift 2
verifast -rustc_args "$rustc_args" -skip_specless_fns -allow_assume -allow_dead_code -extern_spec upcast_rule=upcast_rule.rsspec -focus "$at" "$@" verified/lib.rs > "logs/$(echo "$at" | tr '/:' '__')" 2>&1 || true
EOF
JOBS=$(getconf _NPROCESSORS_ONLN)
xargs -P "$JOBS" -I AT bash one.sh "$RUSTC_ARGS" AT < unwind.txt
xargs -P "$JOBS" -I AT bash one.sh "$RUSTC_ARGS" AT -ignore_unwind_paths < ignore-unwind.txt
set +x
for at in $(cat all.txt); do
  log="logs/$(echo "$at" | tr '/:' '__')"
  grep -q '^0 errors found' "$log" || { echo "::error::VeriFast fails at $at"; cat "$log"; exit 1; }
done
set -x
cat logs/* > "$OUT"
[ "$(sed -n 's/^0 errors found (\([0-9]*\) statements verified).*/\1/p' "$OUT" | awk '{ n += $1 } END { print n }')" = "$STATEMENTS" ]
echo "0 errors found ($STATEMENTS statements verified, in $(wc -l < all.txt) runs)"

# -skip_specless_fns lists the trait methods it skipped. None of them may belong to StrSearcher.
if grep -E 'skipped|UNCHECKED' "$OUT" | grep 'StrSearcher'; then
  echo "::error::A StrSearcher method was skipped."
  false
fi
cd "$HERE"

refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
grep 'No refinement errors found' "$OUT"

# The refinement checker does not compare what happens while unwinding. So also compare the text of the two crates:
# rustc prints them without the comments of str/pattern.rs, and so without the annotations. text.diff lists every
# difference; README.md explains them. (rustc reports errors about the `safety` crate here, after it has printed.)
text() { rustup run nightly-2026-09-25 rustc $RUSTC_ARGS --crate-type lib -Zunpretty=expanded "$1/lib.rs" 2> /dev/null | sed -n '/^pub mod str {/,$p'; }
text original > "$WORK/original.txt"
text verified > "$WORK/verified.txt"
[ "$(wc -l < "$WORK/original.txt")" -gt 1800 ]
if ! diff -U0 "$WORK/original.txt" "$WORK/verified.txt" | grep '^[-+] ' | diff text.diff -; then
  echo "::error::verified/ differs from original/ in other places than those listed in text.diff."
  false
fi

# original/str/pattern.rs is library/core/src/str/pattern.rs except for 8 lines (README.md, "The eight adjusted
# lines"). Undo those and check that nothing else differs.
if ! sed -e 's/iter\.as_str()\.len()/iter.iter.len()/' -e 's/ s\.as_str()\.len()/ s.iter.iter.len()/' original/str/pattern.rs | diff - ../../../../library/core/src/str/pattern.rs; then
  echo "::error title=Please update verifast-proofs/core/str/pattern.rs-str-searcher::original/str/pattern.rs differs from library/core/src/str/pattern.rs in more than the 8 adjusted lines."
  false
fi

# No assume is left (A3 is now the rule in upcast_rule.rsspec, which must hold exactly one lemma), and the one function
# with an assumed body (README.md, T1).
[ "$(cat verified/lib.rs verified/str/*.rs client/*.rs | grep -v 'kani::assume' | grep -c 'assume(')" = 0 ]
[ "$(grep -c '^lem ' upcast_rule.rsspec)" = 1 ]
[ "$(cat verified/lib.rs verified/str/*.rs client/*.rs | grep -c 'assume_correct')" = 1 ]
