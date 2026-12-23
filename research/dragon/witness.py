"""Build a traced standalone Dragon from the locally reviewed Rust sources."""
if not __debug__: raise RuntimeError("Assertions must be enabled")
import pathlib, subprocess, re, tempfile, os
P=pathlib.Path
root=P(__file__).resolve().parents[2]/"library/core/src/num/imp"
def read(s): return (root/s).read_text()
def build(w):
    big=read("bignum.rs")
    big=big[big.index("pub trait FullOps"):big.index("// this one is used for testing only.")]
    big=big.replace("impl crate::clone::UseCloned for $name {}", "")
    marker="let mut sz = cmp::max(self.size, other.size);"
    assert big.count(marker)==1
    big=big.replace(marker,marker+'''
                println!("add {}:{} {}:{}", self.size, self.bit_length(),
                         other.size, other.bit_length());''')
    dec=read("flt2dec/decoder.rs")
    dec=dec[dec.index("pub struct Decoded"):].split("}")[0]+"}"
    m=read("flt2dec/mod.rs")
    rounding=m[m.index("pub fn round_up"):].split("\n}")[0]+"\n}"
    dr=read("flt2dec/strategy/dragon.rs")
    est=read("flt2dec/estimator.rs")
    code="""#![allow(dead_code,unused_imports,stable_features)]
#![feature(bigint_helper_methods,maybe_uninit_slice)]
use std::{cmp,iter,option,clone,fmt,result,mem};
mod num {pub mod imp {
pub mod bignum { BIG }
pub mod flt2dec {
pub const MAX_SIG_DIGITS:usize=17;
DEC
ROUND
pub mod estimator {
EST
}
pub mod dragon {
DR
}
}
}}
use num::imp::flt2dec::{Decoded,dragon::*};
fn main(){
    let mut buf=[mem::MaybeUninit::uninit();32];
    for (label,mant,plus,exp) in [
        ("ordinary",2u64,1u64,-1075i16),
        ("wide",2,1,1250),
        ("rescale",MANT,PLUS,EXP),
        ("last_bit",15,11,-1276)
    ] {
        let d=Decoded{mant,minus:1,plus,exp,inclusive:true};
        println!("{} shortest", label);
        let _=format_shortest(&d,&mut buf);
        println!("{} exact",label);
        let _=format_exact(&d,&mut buf,-1000);
    }
}
"""
    v=(7,2,-1215) if w==64 else (26,5,-1247)
    for name,value in zip(['MANT','PLUS','EXP','BIG','DEC','ROUND','EST','DR'],[*v,big,dec,rounding,est,dr]):
        code=re.sub(r'\b'+name+r'\b',lambda _:str(value),code)
    code=code.replace('#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]', '#[cfg(limb32)]')
    return code.replace('#[cfg(target_pointer_width = "64")]', '#[cfg(limb64)]')
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        for w in (64,32):
            src=P(td)/'trace.rs'
            src.write_text(build(w))
            exe=src.with_suffix('')
            subprocess.run(['rustc','--crate-name','trace','--edition=2021','--cfg',f'limb{w}',str(src),'-o',str(exe)],check=True,env=dict(os.environ,RUSTC_BOOTSTRAP='trace'))
            out=subprocess.check_output([str(exe)],text=True)
            print(w,out.rstrip())
            # Keep numeric bit length separate from allocated prefix length.
            def rows(label):
                section = out.split(label+" shortest\n")[1].split(label+" exact\n")[0]
                return [tuple(map(int,re.findall(r'\d+',line))) for line in section.splitlines()]
            n = 1280//w
            ordinary = 1080//w+1
            assert rows("ordinary")[0][0] == ordinary
            assert rows("wide")[0][0] == n
            assert f"wide exact\nadd {n}:1142 {n}:1252" in out
            first, loop1, loop2 = rows("rescale")
            assert all(max(row[0],row[2]) < n for row in (first,loop1))
            assert loop2[2] == n and loop2[3] > (n-1)*w
            assert rows("last_bit")[2][2:] == (n,1280)
