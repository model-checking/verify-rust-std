# The strict verifier reports rustc's constant if span and subexpressions
# inside the unselected AtomicBool::swap arm. Any other range fails this gate.
FNR == NR {
    if ($0 ~ /^    pub const fn swap\(&self, val: bool,/) { fn++ ; in_swap=1 }
    if (in_swap && /^        if EMULATE_ATOMIC_BOOL \{$/) first=FNR
    if (in_swap && /^        } else \{$/) middle=FNR
    if (in_swap && middle && /^        }$/) last=FNR
    if (in_swap && /^    }$/) in_swap=0
    next
}
/error:|Fatal error|Detected an inconsistency|panicked at/ { bad=1 }
/: dead code$/ {
    count++
    if (!match($0, /\/sync\/atomic\.rs\([0-9]+,[0-9]+(-([0-9]+,)?[0-9]+)?\): dead code$/)) { bad=1; next }
    coords=substr($0,RSTART+length("/sync/atomic.rs("))
    sub(/\): dead code$/, "", coords)
    split(coords, ends, "-")
    split(ends[1], start, ",")
    split(ends[2], finish, ",")
    a=start[1]+0; b=(finish[2]!="" ? finish[1]+0 : a)
    if (a==first && b==last) header++
    else if (a>first && b<middle) arm++
    else {print "unexpected dead range " coords > "/dev/stderr"; bad=1}
}
END {
    if (fn!=1 || !(first<middle && middle<last) || header!=1 || !arm || bad) exit 1
    print count " dead-code diagnostics matched the target-constant swap branch"
}
