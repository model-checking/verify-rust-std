#!/bin/bash
#
# Negative tests for the proof in ../iter.rs (Challenge 18): wrong variants of verified/ that have to be refused.
#
# Compare alloc/collections/linked_list.rs-negative, which holds one wrong variant. Here the variants are not copies of the proof:
# each is ../iter.rs/verified with one small edit, listed in mutants.txt and refinement-mutants.txt, which also say what VeriFast
# has to answer. The script passes only if
#   - the unchanged proof passes in this same harness (VeriFast: 0 errors; refinement checker: no errors),
#   - every variant in mutants.txt is refused by VeriFast with the message listed there, while verifying the function listed there
#     (a variant that is accepted, or refused for another reason, such as a parse error or an error in another function, fails), and
#   - every variant in refinement-mutants.txt is accepted by VeriFast and refused by the refinement checker with the listed message, and
#   - every variant in postcondition-mutants.txt (one false postcondition, `1 == 2`, for each function of ../iter.rs/functions.txt) is
#     refused by VeriFast while verifying that function: otherwise the proof of that function would be vacuous, and
#   - every variant in unwind-mutants.txt is refused, with the listed message in the listed function, by VeriFast WITHOUT
#     -ignore_unwind_paths and with -focus on that function, as ../iter.rs/verify.sh checks the functions of ../iter.rs/unwind-functions.txt:
#     planted faults on the paths after a panic, and false postconditions (`1 == 2`) for the normal path and for the path after a panic.
# Each of them is run with debug assertions and overflow checks on and off, like ../iter.rs/verify.sh does.
#
# This proof needs the changed VeriFast of ../iter.rs/README.md, so this script is not called from check-verifast-proofs-negative.sh,
# which uses the released VeriFast, and would fail. It is run by .github/workflows/verifast-challenge-18.yml, in the way ../iter.rs/verify.sh is:
#   PATH=<patched VeriFast>/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# Optional: JOBS=n runs n cases at a time (default 4); ONLY=name runs the unchanged proof and the one variant called name.

export VFVERSION=26.10

SELF="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
cd "$(dirname "$0")" || exit 1
HERE=$(pwd)
PROOF=$HERE/../iter.rs

# Keep these in step with ../iter.rs/verify.sh; the checks in the main part below stop the script if they are not.
VFFLAGS="-skip_specless_fns -ignore_unwind_paths -track_ref_mut"
UWFLAGS="-skip_specless_fns -track_ref_mut"
SPECS="-extern_spec std=proved_ch17.rsspec -extern_spec std=proved_split.rsspec -extern_spec std=iter_len.rsspec -extern_spec std=double_ended.rsspec"

# field NAME N FILE: the N-th field of the line of FILE whose first field is NAME. Fields are separated by " @@ ".
field() { awk -F ' @@ ' -v n="$1" -v i="$2" '$1 == n { print $i }' "$3"; }

# names FILE: the first field of every line of FILE that is not a comment.
names() { awk -F ' @@ ' '!/^#/ && NF > 1 { print $1 }' "$1"; }

# ---------------------------------------------------------------------------------------------------------------------------
# One case: `verify.sh --case KIND NAME DEBUG`, KIND = control | mutant | refinement, DEBUG = on | off. Prints a log, and writes
# PASS or FAIL to $NEG_TMP/log/KIND.NAME.DEBUG.status.
run_case() {
  KIND=$1; NAME=$2; DEBUG=$3
  LOG=$NEG_TMP/log/$KIND.$NAME.$DEBUG
  D=$NEG_TMP/work/$KIND.$NAME.$DEBUG
  RUSTC_ARGS="--edition 2024 -C debug-assertions=$DEBUG -C overflow-checks=$DEBUG${VFTARGET:+ --target $VFTARGET}"
  mkdir -p "$D" && cp -R "$PROOF/verified" "$PROOF/original" "$D/" && cp "$PROOF"/*.rsspec "$D/" || { echo FAIL > "$LOG.status"; exit 1; }
  echo "== $KIND $NAME (debug assertions $DEBUG)" > "$LOG"
  ( case_steps ) >> "$LOG" 2>&1
  if [ $? = 0 ]; then echo PASS > "$LOG.status"; else echo FAIL > "$LOG.status"; fi
}

fail() { echo "FAIL: $*"; exit 1; }

# edit FILE N OLD NEW: in D/verified/FILE, replace the N-th occurrence of the text OLD by NEW, and show the changed line.
edit() {
  MUT_OLD=$3 MUT_NEW=$4 awk -v want="$2" -v file="$1" '
    BEGIN { o = ENVIRON["MUT_OLD"]; w = ENVIRON["MUT_NEW"]; if (o == "") exit 2 }
    {
      s = $0; out = ""; hit = 0
      while ((i = index(s, o)) > 0) {
        c++
        if (c == want) { out = out substr(s, 1, i - 1) w; hit = 1; done = 1 } else { out = out substr(s, 1, i + length(o) - 1) }
        s = substr(s, i + length(o))
      }
      out = out s
      if (hit) { printf "  edit: verified/%s, line %d\n    - %s\n    + %s\n", file, NR, $0, out > "/dev/stderr" }
      print out
    }
    END { if (!done) { print "FAIL: the text occurs " c + 0 " times in verified/" file ", not " want " times" > "/dev/stderr"; exit 1 } }
  ' "$D/verified/$1" > "$D/edit.tmp" || fail "cannot make the variant (see above)"
  cmp -s "$D/edit.tmp" "$D/verified/$1" && fail "the edit does not change verified/$1"
  mv "$D/edit.tmp" "$D/verified/$1"
}

# vf: run VeriFast on D/verified, output in D/vf.out, status in VFSTATUS.
vf() {
  ( cd "$D" && verifast -rustc_args "$RUSTC_ARGS" $VFFLAGS $SPECS verified/lib.rs > vf.out 2>&1 )
  VFSTATUS=$?
}

# vf_unwind LOC: the same without -ignore_unwind_paths, only for the function that starts at LOC (FILE:LINE).
vf_unwind() {
  ( cd "$D" && verifast -allow_dead_code -rustc_args "$RUSTC_ARGS" $UWFLAGS $SPECS -focus "$1" verified/lib.rs > vf.out 2>&1 )
  VFSTATUS=$?
}

# rc: run the refinement checker on D/original and D/verified, output in D/rc.out, status in RCSTATUS.
rc() {
  ( cd "$D" && refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > rc.out 2>&1 )
  RCSTATUS=$?
}

case_steps() {
  case $KIND in
    control)
      vf
      [ $VFSTATUS = 0 ] || { tail -n 20 "$D/vf.out"; fail "VeriFast refuses the unchanged proof."; }
      grep '^0 errors found' "$D/vf.out" || fail "VeriFast did not report 0 errors for the unchanged proof."
      rc
      [ $RCSTATUS = 0 ] || { tail -n 20 "$D/rc.out"; fail "The refinement checker refuses the unchanged proof."; }
      grep '^No refinement errors found' "$D/rc.out" || fail "The refinement checker did not report success for the unchanged proof."
      ;;
    mutant|postcondition)
      if [ "$KIND" = mutant ]; then LIST=mutants.txt; else LIST=postcondition-mutants.txt; fi
      FILE=$(field "$NAME" 2 $LIST); N=$(field "$NAME" 3 $LIST)
      OLD=$(field "$NAME" 4 $LIST); NEW=$(field "$NAME" 5 $LIST)
      WANTFN=$(field "$NAME" 6 $LIST); WANTMSG=$(field "$NAME" 7 $LIST)
      [ -n "$FILE" ] && [ -n "$WANTMSG" ] || fail "no complete line for $NAME in $LIST"
      edit "$FILE" "$N" "$OLD" "$NEW"
      vf
      [ $VFSTATUS != 0 ] || fail "VeriFast ACCEPTS the wrong variant."
      grep -q '^0 errors found' "$D/vf.out" && fail "VeriFast exits with an error status but reports 0 errors."
      # The first error message, and the function VeriFast was verifying when it found it (the first "Verifying function" note after it).
      MSG=$(awk '/: error: / { sub(/^.*: error: /, ""); print; exit }' "$D/vf.out")
      FN=$(awk '/: error: / { e = 1 }
                e && index($0, ": note: Verifying function \047") {
                  s = substr($0, index($0, "Verifying function \047") + 20); sub(/\047$/, "", s); print s; exit }' "$D/vf.out")
      [ -n "$MSG" ] || { tail -n 20 "$D/vf.out"; fail "VeriFast refuses the variant without an error message of the form 'file(line,col): error: ...'."; }
      [ "$FN" = "slice::iter::$WANTFN" ] || { echo "  VeriFast says: $MSG"; fail "refused while verifying '$FN', expected 'slice::iter::$WANTFN'."; }
      [[ $MSG == "$WANTMSG"* ]] || { echo "  VeriFast says: $MSG"; fail "refused with another message than the expected '$WANTMSG...'."; }
      echo "  refused in $WANTFN:"
      echo "    $MSG"
      ;;
    unwind)
      # name @@ one or more edits (file @@ N @@ OLD @@ NEW), made in that order @@ function @@ message.
      NFIELDS=$(awk -F ' @@ ' -v n="$NAME" '$1 == n { print NF }' unwind-mutants.txt)
      [ "${NFIELDS:-0}" -ge 7 ] && [ $(( (NFIELDS - 3) % 4 )) = 0 ] || fail "no complete line for $NAME in unwind-mutants.txt"
      WANTFN=$(field "$NAME" $((NFIELDS - 1)) unwind-mutants.txt); WANTMSG=$(field "$NAME" "$NFIELDS" unwind-mutants.txt)
      [ -n "$WANTMSG" ] || fail "no message for $NAME in unwind-mutants.txt"
      I=2
      while [ "$I" -le $((NFIELDS - 2)) ]; do
        edit "$(field "$NAME" $I unwind-mutants.txt)" "$(field "$NAME" $((I + 1)) unwind-mutants.txt)" \
          "$(field "$NAME" $((I + 2)) unwind-mutants.txt)" "$(field "$NAME" $((I + 3)) unwind-mutants.txt)"
        I=$((I + 4))
      done
      # The edits do not add or remove lines, so the function starts where the run of the unchanged proof says it does.
      LOC=$(awk -F '\t' -v f="$WANTFN" '$1 == f { print $2; exit }' "$NEG_TMP/places")
      [ -n "$LOC" ] || fail "no place found for $WANTFN"
      vf_unwind "$LOC"
      [ $VFSTATUS != 0 ] || fail "VeriFast ACCEPTS the wrong variant."
      grep -q '^0 errors found' "$D/vf.out" && fail "VeriFast exits with an error status but reports 0 errors."
      MSG=$(awk '/: error: / { sub(/^.*: error: /, ""); print; exit }' "$D/vf.out")
      # The function: the first "Verifying function" note after the error, or, for an error in the check of the function against
      # the contract that its type implies, the "Function '...': Function prototype implementation check" note.
      FN=$(awk '/: error: / { e = 1 }
                e && index($0, ": note: Verifying function \047") {
                  s = substr($0, index($0, "Verifying function \047") + 20); sub(/\047$/, "", s); print s; exit }
                e && index($0, ": note: Function \047") && index($0, "\047: Function prototype implementation check") {
                  s = substr($0, index($0, "Function \047") + 10); sub(/\047: Function prototype implementation check$/, "", s); print s; exit }' "$D/vf.out")
      [ -n "$MSG" ] || { tail -n 20 "$D/vf.out"; fail "VeriFast refuses the variant without an error message of the form 'file(line,col): error: ...'."; }
      [ "$FN" = "slice::iter::$WANTFN" ] || { echo "  VeriFast says: $MSG"; fail "refused while verifying '$FN', expected 'slice::iter::$WANTFN'."; }
      [[ $MSG == "$WANTMSG"* ]] || { echo "  VeriFast says: $MSG"; fail "refused with another message than the expected '$WANTMSG...'."; }
      echo "  refused in $WANTFN, on the paths after a panic too:"
      echo "    $MSG" | cut -c 1-300
      ;;
    refinement)
      FILE=$(field "$NAME" 2 refinement-mutants.txt); N=$(field "$NAME" 3 refinement-mutants.txt)
      OLD=$(field "$NAME" 4 refinement-mutants.txt); NEW=$(field "$NAME" 5 refinement-mutants.txt)
      WANTMSG=$(field "$NAME" 6 refinement-mutants.txt)
      [ -n "$FILE" ] && [ -n "$WANTMSG" ] || fail "no complete line for $NAME in refinement-mutants.txt"
      edit "$FILE" "$N" "$OLD" "$NEW"
      vf
      [ $VFSTATUS = 0 ] || { tail -n 20 "$D/vf.out"; fail "VeriFast refuses the variant, which is not the point of this one."; }
      grep '^0 errors found' "$D/vf.out" || fail "VeriFast did not report 0 errors."
      rc
      [ $RCSTATUS != 0 ] || fail "The refinement checker ACCEPTS the variant."
      grep -q '^No refinement errors found' "$D/rc.out" && fail "The refinement checker exits with an error status but reports success."
      LINE=$(grep -E -m 1 -- "$WANTMSG" "$D/rc.out") || { head -n 5 "$D/rc.out" | cut -c 1-400; fail "refused, but not with the expected message (a regular expression): $WANTMSG"; }
      echo "  accepted by VeriFast, refused by the refinement checker:"
      echo "    $LINE" | cut -c 1-300
      ;;
  esac
}

if [ "${1:-}" = "--case" ]; then
  shift
  run_case "$@"
  exit 0
fi

# ---------------------------------------------------------------------------------------------------------------------------
# The main part.
START=$(date +%s)
stop() { echo "::error::$1"; exit 1; }

command -v verifast > /dev/null || stop "verifast is not on the PATH (the patched VeriFast of ../iter.rs/README.md)."
command -v refinement-checker > /dev/null || stop "refinement-checker is not on the PATH."

# The options of VeriFast and of rustc have to be those of ../iter.rs/verify.sh.
V=$PROOF/verify.sh
grep -qF -- "-rustc_args \"\$RUSTC_ARGS\" $VFFLAGS \$SPECS verified/lib.rs" "$V" || stop "The VeriFast options of ../iter.rs/verify.sh are not '$VFFLAGS' any more."
grep -qF -- "SPECS=\"$SPECS\"" "$V" || stop "The -extern_spec files of ../iter.rs/verify.sh are not '$SPECS' any more."
grep -qF -- 'RUSTC_ARGS="--edition 2024 -C debug-assertions=$DEBUG -C overflow-checks=$DEBUG${VFTARGET:+ --target $VFTARGET}"' "$V" \
  || stop "The rustc options of ../iter.rs/verify.sh have changed."

MUTANTS=$(names mutants.txt)
REFINEMENTS=$(names refinement-mutants.txt)
POSTS=$(names postcondition-mutants.txt)
UNWINDS=$(names unwind-mutants.txt)
[ -z "$(printf '%s\n%s\n%s\n%s\n' "$MUTANTS" "$REFINEMENTS" "$POSTS" "$UNWINDS" | sort | uniq -d)" ] \
  || stop "A name occurs twice in mutants.txt, refinement-mutants.txt, postcondition-mutants.txt and unwind-mutants.txt."
NM=$(printf '%s\n' "$MUTANTS" | wc -l | tr -d ' '); NR=$(printf '%s\n' "$REFINEMENTS" | wc -l | tr -d ' ')
NP=$(printf '%s\n' "$POSTS" | wc -l | tr -d ' '); NU=$(printf '%s\n' "$UNWINDS" | wc -l | tr -d ' ')
# Every function of unwind-mutants.txt is one whose paths after a panic ../iter.rs/verify.sh checks, and each of those has its
# false postcondition for the normal path there.
awk -F ' @@ ' '!/^#/ && NF > 1 { print $(NF - 1) }' unwind-mutants.txt | sort -u | while IFS= read -r FN; do
  grep -qxF "$FN" "$PROOF/unwind-functions.txt" "$PROOF/unwind-helpers.txt" || { echo "not in ../iter.rs/unwind-functions.txt or unwind-helpers.txt: $FN"; exit 1; }
done || stop "unwind-mutants.txt names a function whose paths after a panic ../iter.rs/verify.sh does not check."
[ "$(awk -F ' @@ ' '!/^#/ && NF > 1 && $1 ~ /^probe_ens_/ { print $(NF - 1) }' unwind-mutants.txt | sort)" = "$(cat "$PROOF/unwind-functions.txt" "$PROOF/unwind-helpers.txt" | sort)" ] \
  || stop "unwind-mutants.txt does not have exactly one probe_ens_ variant for each function of ../iter.rs/unwind-functions.txt and unwind-helpers.txt."
# Every function of ../iter.rs/functions.txt has its false postcondition.
[ "$(awk -F ' @@ ' '!/^#/ && NF > 1 { print $6 }' postcondition-mutants.txt | sort)" = "$(sort "$PROOF/functions.txt")" ] \
  || stop "postcondition-mutants.txt does not have exactly one variant for each function of ../iter.rs/functions.txt."
if [ -n "${ONLY:-}" ]; then
  MUTANTS=$(printf '%s\n' "$MUTANTS" | grep -x -- "$ONLY"); REFINEMENTS=$(printf '%s\n' "$REFINEMENTS" | grep -x -- "$ONLY")
  POSTS=$(printf '%s\n' "$POSTS" | grep -x -- "$ONLY"); UNWINDS=$(printf '%s\n' "$UNWINDS" | grep -x -- "$ONLY")
fi

TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
mkdir "$TMP/log" "$TMP/work"
export NEG_TMP=$TMP VFTARGET

# Where each function starts: "function<TAB>file:line", from a run of the unchanged proof (as in ../iter.rs/verify.sh).
( cd "$PROOF" && verifast -verbose 1 -rustc_args "--edition 2024 -C debug-assertions=on -C overflow-checks=on${VFTARGET:+ --target $VFTARGET}" \
    $VFFLAGS $SPECS verified/lib.rs ) 2>&1 \
  | sed -nE "s/^ *[0-9.]+s: ([^(]+)\(([0-9]+),[^)]*\): Verifying function 'slice::iter::(.*)'$/\3"$'\t'"\1:\2/p" > "$TMP/places"
[ -s "$TMP/places" ] || stop "Could not find where the functions start."

# The list of cases, one per line: KIND NAME DEBUG.
{
  for DEBUG in on off; do echo "control proof $DEBUG"; done
  for DEBUG in on off; do for M in $MUTANTS; do echo "mutant $M $DEBUG"; done; done
  for DEBUG in on off; do for M in $REFINEMENTS; do echo "refinement $M $DEBUG"; done; done
  for DEBUG in on off; do for M in $POSTS; do echo "postcondition $M $DEBUG"; done; done
  for DEBUG in on off; do for M in $UNWINDS; do echo "unwind $M $DEBUG"; done; done
} > "$TMP/cases"

xargs -P "${JOBS:-4}" -L 1 bash "$SELF" --case < "$TMP/cases"

# Show the logs in the order of the list, and count.
PASSED=0; FAILED=0
while read -r KIND NAME DEBUG; do
  cat "$TMP/log/$KIND.$NAME.$DEBUG" 2> /dev/null
  if [ "$(cat "$TMP/log/$KIND.$NAME.$DEBUG.status" 2> /dev/null)" = PASS ]; then
    PASSED=$((PASSED + 1))
  else
    FAILED=$((FAILED + 1)); echo "FAILED: $KIND $NAME (debug assertions $DEBUG)"
  fi
done < "$TMP/cases"

SECONDS_USED=$(( $(date +%s) - START ))
echo "$PASSED cases passed, $FAILED failed; $SECONDS_USED seconds."
[ "$FAILED" = 0 ] || stop "Some cases failed."
if [ -z "${ONLY:-}" ]; then
  echo "ok: the unchanged proof passes; $NM wrong variants are refused by VeriFast, with the expected message in the expected function;"
  echo "ok: $NR variants are accepted by VeriFast and refused by the refinement checker (debug assertions on and off)"
  echo "ok: $NP false postconditions, one for each function of functions.txt, are refused by VeriFast in that function"
  echo "ok: $NU variants are refused by VeriFast without -ignore_unwind_paths, with the expected message in the expected function"
fi
echo "ALL CHECKS PASSED"
