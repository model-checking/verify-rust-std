# Prints every `on_unwind_ens` clause in the given files, with the function that it belongs to. verify.sh compares the result with
# panic-contracts.txt, so a clause that is changed, added or removed shows.
exec awk '
  /^[ \t]*(pub )?(unsafe )?fn / { name = $0; sub(/^[ \t]*/, "", name); sub(/ *\{$/, "", name) }
  /on_unwind_ens/ && !/^[ \t]*\/\/[^@]/ { print FILENAME ": " name; clause = 1 }
  clause { line = $0; sub(/^[ \t]*/, "", line); print "    " line; if (line ~ /;([ \t]*\/\/.*)?$/) clause = 0 }
' "$@"
