"""Exact integer certificate for the scaling and loop bounds, no float math."""
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
root = Path(__file__).resolve().parents[2] / 'library/core/src/num/imp'
dragon = (root/'flt2dec/strategy/dragon.rs').read_text()
est = (root/'flt2dec/estimator.rs').read_text()
assert '(((nbits + exp as i64) * 1292913986) >> 32) as i16' in est
assert '64 - (mant - 1).leading_zeros() as i64' in est
assert dragon.count('.add(') == 3

# Check the little-endian constants used by mul_pow10.
for n in (16,32,64,128,256):
    tables = re.findall(rf'static POW5TO{n}: .*?=\s*\[([^]]+)\]', dragon, re.S)
    assert len(tables) == 2
    for w,table in zip((32,64),tables):
        digits = [int(x,16) for x in table.split(',') if x.strip()]
        assert digits[-1] and all(0 <= x < 1<<w for x in digits)
        assert sum(x << (i*w) for i,x in enumerate(digits)) == 5**n
assert [int(x) for x in re.search(r'static POW10: .*?=\s*\[([^]]+)\]',dragon,re.S)[1].split(',')] == [10**i for i in range(10)]

peak = [0,0,0]
classes = 0
for e in range(-1076,971):
    for b in range(56):
        # All positive estimator arguments x with bit_length(x-1) == b.
        hi = 1<<b
        lo = (hi>>1)+1
        k = ((b+e)*1292913986)>>32
        assert abs(k)<512
        factor = (1<<max(0,e))*10**max(0,-k)
        s = (1<<max(0,-e))*10**max(0,k)
        assert 0 < lo*factor <= hi*factor < 10*s
        # First shortest sum, all loop sums, exact sum respectively.
        bounds = (hi*factor,11*s-1,hi*factor+s//2)
        for i,x in enumerate(bounds):
            peak[i] = max(peak[i],x.bit_length())
        # Includes 8S and the 10S rescaling transient, before subtraction.
        bits = max(bounds).bit_length()
        for w in (32,64):
            proposed = (max(-e,e+55,64)+16+w-1)//w+1
            assert (bits+w-1)//w <= proposed < 1280//w
        classes += 1
print('Exponent/width classes:', classes)
print('Bit upper bounds (shortest initial, loop, exact):',peak)
for w in (32,64):
    used=(max(peak)+w-1)//w
    print(w,'bits per limb:',used,'of',1280//w)
    assert used == (17 if w==64 else 34)
