"""Generate concrete Kani harnesses from the traced source without print calls."""
from witness import build
import pathlib, re, sys

for w in (64, 32):
    s = build(w).split("fn main(){")[0]
    s = s.replace("use flt2dec::", "use self::flt2dec::")
    s = s.replace(f"#[cfg(limb{w})]", "").replace(f"#[cfg(limb{96-w})]", "#[cfg(any())]")
    s = re.sub(r'println!\("add .*?\);', '', s, flags=re.S)
    s = re.sub(r'#!\[feature.*?\]', '', s)
    # Inline the same verification modules that verify-std discovers.
    base = pathlib.Path(__file__).resolve().parents[2] / "library/core/src/num/imp"
    dragon = base/"flt2dec/strategy/dragon"
    def module(src):
        return src.read_text().replace("use crate::kani;", "")
    full = s
    # Only the default, non-inductive entry points participate in the
    # standalone witness. The step models use core's own paths and types.
    code = module(dragon/"prefix.rs").replace("crate::hint::", "std::hint::")
    helpers = code[code.index("pub(super) fn induction"):code.index("fn mul(")]
    helpers = helpers.replace("crate::ptr::", "std::ptr::")
    helpers = "use super::super as flt2dec;\nuse std::{cmp::Ordering, mem::MaybeUninit};\n" + helpers
    init = module(base/"flt2dec/initialized.rs").replace("crate::hint::", "std::hint::")
    init = init.replace("crate::sync::", "std::sync::")
    full = full.replace("pub mod flt2dec {", "pub mod flt2dec {\nmod initialized {\n"+init+"\n}")
    helpers = "pub(super) use super::super::initialized::require;\n" + helpers
    decl = "#[cfg(kani)]\nmod prefix;"
    assert decl in full
    full = full.replace(decl, "mod prefix {\n"+helpers+"\n}")
    s = s.replace(decl, "")
    for mod in ("capacity", "verification", "path"):
        decl = f"#[cfg(kani)]\nmod {mod};"
        assert decl in full
        full = full.replace(decl, f"mod {mod} {{\n{module(dragon/(mod+'.rs'))}\n}}")
        s = s.replace(decl, "")
    full = full.replace("pub trait FullOps", "mod dragon_add {\n" + module(base/"dragon_add.rs") + "\n}\npub trait FullOps")
    full = full.replace('target_pointer_width = "64"', "all()" if w == 64 else "any()")
    (pathlib.Path(sys.argv[1])/f"sites{w}.rs").write_text(full)
    # Use the in-tree last_bit harness. No extra branches in Dragon.
    if w == 64:
        for name in ("capacity", "path"):
            body = module(dragon/(name+".rs")).replace("use super::estimate_scaling_factor;", "use self::estimator::estimate_scaling_factor;")
            (pathlib.Path(sys.argv[1])/(name+".rs")).write_text("mod estimator {\n" + (base/"flt2dec/estimator.rs").read_text()+"\n}\n"+body)
    # Independent, short replay of the successful second addition. Compute
    # the starting values and expected result with Python integers.
    scale = 1 << 1276
    unit = 10**383
    r1 = 15 * unit % scale
    assert unit < r1 and r1 + 11 * unit < scale
    r2 = (10*r1) % scale
    margin = 110 * unit
    assert margin.bit_length() == 1280 and r2 + margin < 1 << 1280

    def array(x):
        return str([(x >> i) & ((1 << w) - 1) for i in range(0, 1280, w)])

    n = 1280 // w
    replay = s.split("pub mod flt2dec {")[0] + "}}"
    start = 'pub trait FullOps'
    replay = replay.replace(start, f"""
    #[kani::proof]
    #[kani::unwind({n+2})]
    fn replay() {{
        let mut plus = Big {{ size: {n}, base: {array(11*unit)} }};
        let mut rem = Big {{ size: {n}, base: {array(r2)} }};
        plus.mul_small(10);
        assert!(plus.base[{n-1}] >> {w-1} == 1);
        let sum = rem.add(&plus);
        assert!(sum.size == {n});
        let expected: [Digit; {n}] = {array(r2+margin)};
        for i in 0..{n} {{
            assert!(sum.base[i] == expected[i]);
        }}
        kani::cover(true, "all digits matched");
    }}
    """ + start)
    (pathlib.Path(sys.argv[1])/f'replay{w}.rs').write_text(replay)
