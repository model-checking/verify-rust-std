"""Generate concrete Kani harnesses from the traced source without print calls."""
from witness import build
import pathlib, re, sys

for w in (64, 32):
    s = build(w).split("fn main(){")[0]
    s = s.replace("use flt2dec::", "use self::flt2dec::")
    s = s.replace(f"#[cfg(limb{w})]", "").replace(f"#[cfg(limb{96-w})]", "#[cfg(any())]")
    s = re.sub(r'println!\("add .*?\);', '', s, flags=re.S)
    s = re.sub(r'#!\[feature.*?\]', '', s)
    marker = 'up = scale.cmp(mant.clone().add(&plus)) < rounding;'
    assert s.count(marker)==1
    s = s.replace(marker, marker + """
        if i == 2 {
            assert!(down || up);
            assert!(plus.bit_length() == 1280);
            assert!(plus.digits().len() * Digit::BITS as usize == 1280);
            kani::cover(true, "second add returned with bit 1280 set in plus");
            break;
        } else {
            assert!(!down && !up);
        }""")
    s += """
#[kani::proof]
#[kani::unwind(45)]
fn last_bit() {
    let mut buf = [mem::MaybeUninit::uninit(); 32];
    let d = Decoded {mant:15, minus:1, plus:11, exp:-1276, inclusive:true};
    let (digits, _) = format_shortest(&d, &mut buf);
    assert!(digits.len() == 2);
}
"""
    s = s.replace("unwind(45)", f"unwind({1280//w + 2})")
    (pathlib.Path(sys.argv[1])/f'last{w}.rs').write_text(s)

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
    replay = s.split('#[kani::proof]')[0]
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
