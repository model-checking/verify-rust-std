set -e

export VFVERSION=26.10

# Negative tests of the proof in ../pattern.rs-str-searcher: every patch in mutants/ breaks the proof or the code, and has to be
# refused. Each patch says in its header what it breaks, which declaration VeriFast checks (Focus), which tool has to refuse it,
# and, for VeriFast, the start of the expected message.
#
# Like ../pattern.rs-str-searcher/verify.sh, this needs the changed VeriFast that ../pattern.rs-str-searcher/README.md names, so it
# is not called from check-verifast-proofs-negative.sh: with release 26.10 every mutant would fail for the wrong reason. It is run
# by .github/workflows/verifast-challenge-21.yml. Put the `bin` directory of that VeriFast on the PATH.
#
#   bash verify.sh [NAME-PREFIX]
#
# The proof is for aarch64 without NEON. On another host, run with VFTARGET=aarch64-unknown-linux-gnu.

cd "$(dirname "$0")"
PROOF=$(cd ../pattern.rs-str-searcher && pwd)
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }
field() { sed -n "s/^$1: //p" "$2" | head -n 1; }

# The options of ../pattern.rs-str-searcher/verify.sh (paths after a panic included), on one declaration at a time (-focus).
vf() { # PROOF-DIR FOCUS OUT
  # A focus in library_bodies.rs is in the client that ../pattern.rs-str-searcher/verify.sh adds to a copy of verified/; add it
  # here the same way.
  case "$2" in
    library_bodies.rs:*)
      rm -rf "$TMP/client"; cp -R "$1" "$TMP/client"
      cp "$1/client/after_panic.rs" "$1/client/library_bodies.rs" "$TMP/client/verified/"
      printf 'mod after_panic;\nmod library_bodies;\n' >> "$TMP/client/verified/lib.rs"
      set -- "$TMP/client" "$2" "$3" ;;
  esac
  ( cd "$1" && verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume -allow_dead_code \
      -extern_spec upcast_rule=upcast_rule.rsspec -focus "verified/$2" verified/lib.rs ) > "$3" 2>&1
}
rc() { # PROOF-DIR OUT: the refinement check of ../pattern.rs-str-searcher/verify.sh
  ( cd "$1" && refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs ) > "$2" 2>&1
}

N=0
FAILED=0
for DEBUG in on off; do
  RUSTC_ARGS="--edition 2021 -C target-feature=-neon${VFTARGET:+ --target $VFTARGET} -C debug-assertions=$DEBUG"

  # A mutant only counts if the proof without it passes with the same tools and options: the refinement check, and each
  # declaration that a mutant focuses on.
  rc "$PROOF" "$TMP/out" && grep -q '^No refinement errors found' "$TMP/out" \
    || { tail -n 20 "$TMP/out"; stop "The proof itself does not refine original/ (debug assertions $DEBUG)."; }
  DONE=" "
  for M in mutants/${1:-}*.patch; do
    [ -e "$M" ] || stop "No mutant matches ${1:-}."
    [ "$(field Refused-by "$M")" = verifast ] || continue
    FOCUS=$(field Focus "$M")
    case "$DONE" in *" $FOCUS "*) continue ;; esac
    vf "$PROOF" "$FOCUS" "$TMP/out" || { tail -n 20 "$TMP/out"; stop "The proof itself is refused: $FOCUS (debug assertions $DEBUG)."; }
    grep -q '^0 errors found' "$TMP/out" || stop "The proof itself does not report 0 errors: $FOCUS (debug assertions $DEBUG)."
    DONE="$DONE$FOCUS "
  done
  echo "ok: without mutants, the proof passes (debug assertions $DEBUG): the refinement check, and $(echo $DONE | wc -w | tr -d ' ') declarations"

  for M in mutants/${1:-}*.patch; do
    NAME=$(field Mutant "$M"); BY=$(field Refused-by "$M"); FOCUS=$(field Focus "$M")
    [ "mutants/$NAME.patch" = "$M" ] || stop "$M: the header names another mutant."
    # A mutant with a Debug field applies only with debug assertions so (its header says why).
    ONLY=$(field Debug "$M")
    [ -z "$ONLY" ] || [ "$ONLY" = "$DEBUG" ] || continue
    rm -rf "$TMP/m"
    cp -R "$PROOF" "$TMP/m"
    patch -s -d "$TMP/m" -p1 < "$M" || stop "$NAME: the patch does not apply to ../pattern.rs-str-searcher."
    N=$((N + 1))
    case "$BY" in
      verifast)
        EXPECT=$(field Expect "$M")
        [ -n "$FOCUS" ] && [ -n "$EXPECT" ] || stop "$NAME: no focus or no expected message."
        if vf "$TMP/m" "$FOCUS" "$TMP/out"; then
          echo "FAIL $NAME ($DEBUG): VeriFast accepts it"; FAILED=$((FAILED + 1)); continue
        fi
        # -focus makes VeriFast verify only the declaration that the mutant changes, so an error is an error in it; a parse
        # or type error does not have the expected message.
        ERR=$(grep -m 1 ': error: ' "$TMP/out" | sed -e 's/^.*: error: //')
        case "$ERR" in
          "$EXPECT"*) echo "ok   $NAME ($DEBUG) -- $(printf '%s' "$ERR" | cut -c 1-100)" ;;
          *) echo "FAIL $NAME ($DEBUG): refused, but not with '$EXPECT': ${ERR:-no error line}"; tail -n 5 "$TMP/out"; FAILED=$((FAILED + 1)) ;;
        esac ;;
      refinement-checker)
        if rc "$TMP/m" "$TMP/out" || grep -q '^No refinement errors found' "$TMP/out"; then
          echo "FAIL $NAME ($DEBUG): the refinement checker accepts it"; FAILED=$((FAILED + 1)); continue
        fi
        echo "ok   $NAME ($DEBUG) -- refinement checker: $(grep -m 1 -i 'error' "$TMP/out" | cut -c 1-100)" ;;
      *) stop "$NAME: Refused-by is neither verifast nor refinement-checker." ;;
    esac
  done
done
echo "$((N - FAILED)) of $N cases refused (each mutant with debug assertions on and off, except where its Debug field says)"
[ "$FAILED" = 0 ] || stop "$FAILED cases were not refused as expected."
echo "ALL NEGATIVE CHECKS PASSED"
