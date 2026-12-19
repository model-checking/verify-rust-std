# Prints a Rust file without its comments, so that what the compiler sees can be compared with `diff`. Taken out: VeriFast's
# `/*@ ... @*/` and `//@ ...`, lines that are a `//` comment only, white space at the end of a line, and empty lines. A `{`
# alone on a line is joined to the line before it (a contract stands between a fn's signature and its `{`).
exec perl -0pe 's{/\*@.*?@\*/}{}gs; s{//@[^\n]*}{}g; s{^[ \t]*//[^\n]*\n}{}mg; s{[ \t]+$}{}mg; s{\n\n+}{\n}g; s{\n[ \t]*\{\n}{ \{\n}g' "$1"
