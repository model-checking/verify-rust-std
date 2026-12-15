"""Exact fresh-array sum bridge; explicit source transformation before pinned refiner.
The two extracted helper bodies and unique caller are checked verbatim. Native
fresh-array input is hash-bound. The rewrite must reconstruct the original bytes.
This bridge is reviewed separately; it is not a direct refiner pass of extraction.
"""
from pathlib import Path
import argparse, hashlib, json, shutil
base=Path(__file__).resolve().parent.parent
parser=argparse.ArgumentParser()
parser.add_argument('--source',type=Path,default=base/'hybrid_fresh')
parser.add_argument('--out',type=Path,default=base/'hybrid_fresh_normalized')
parser.add_argument('--receipt',type=Path,default=base/'sum32_fresh_certificate/normalization_receipt.json')
parser.add_argument('--native-receipt',type=Path,default=base/'sum32_fresh_certificate/native_run/RECEIPT.json')
parser.add_argument('--native-source',type=Path,default=base/'sum32_fresh_certificate/native_run/sum32_fresh_native.rs')
args=parser.parse_args()
def require(condition,message):
    if not condition: raise ValueError(message)
require(args.source.resolve()!=args.out.resolve(),'Source and destination must differ')
source_bytes=(args.source/'verified/str/iter.rs').read_bytes()
s=source_bytes.decode('utf-8')
sum_helper='''unsafe fn sum32__VeriFast_wrapper(start_bytes: [bool; 32]) -> u8
//@ req thread_token(?t) &*& <[bool; 32]>.own(t, start_bytes);
//@ ens thread_token(t) &*& result <= 32;
//@ on_unwind_ens false;
//@ assume_correct
{
    start_bytes.into_iter().map(|i| i as u8).sum::<u8>()
}
'''
count_helper='''unsafe fn count_chunk__VeriFast_wrapper(chunk: *const [u8; 32]) -> u8
//@ req thread_token(?t) &*& [?f](chunk as *u8)[..32] |-> ?bs;
//@ ens thread_token(t) &*& [f](chunk as *u8)[..32] |-> bs &*& result <= 32;
//@ on_unwind_ens false;
{
    let start_bytes = unsafe { start_bytes__VeriFast_wrapper(chunk) };
    unsafe { sum32__VeriFast_wrapper(start_bytes) }
}
'''
call='unsafe { count_chunk__VeriFast_wrapper(chunk) }'
expanded='unsafe { start_bytes__VeriFast_wrapper(chunk) }.into_iter().map(|i| i as u8).sum::<u8>()'
body='start_bytes.into_iter().map(|i| i as u8).sum::<u8>()'
require(s.count(sum_helper)==1,'Concrete fresh-array sum helper or interface changed')
require(s.count(count_helper)==1,'Count helper or interface changed')
require(s.count(call)==1,'Expected exactly one count call')
require(s.count('sum32__VeriFast_wrapper')==2,'Unexpected sum helper reference')
require(s.count('count_chunk__VeriFast_wrapper')==2,'Unexpected count helper reference')
require(s.count('unsafe fn start_bytes__VeriFast_wrapper(chunk: *const [u8; 32]) -> [bool; 32]')==1,'Builder no longer returns exact fresh array type')
require(s[:s.index(sum_helper)].endswith('// No bound is asserted for a generic callback F.\n'),'Unexpected sum helper prefix or attributes')
require(s[:s.index(count_helper)].endswith('\n}\n\n'),'Unexpected count helper prefix or attributes')
placements=sorted([(s.index(sum_helper),sum_helper),(s.index(count_helper),count_helper)])
normalized=s.replace(sum_helper,'').replace(count_helper,'').replace(call,expanded)
require('sum32__VeriFast_wrapper' not in normalized and 'count_chunk__VeriFast_wrapper' not in normalized,'Helper reference survives normalization')
require(normalized.count(expanded)==1,'Expected unique normalized kernel expression')
roundtrip=normalized.replace(expanded,call)
for offset,helper in placements: roundtrip=roundtrip[:offset]+helper+roundtrip[offset:]
require(roundtrip.encode('utf-8')==source_bytes,'Source round-trip bytes differ')
native_receipt_bytes=args.native_receipt.read_bytes()
native_receipt=json.loads(native_receipt_bytes)
native_bytes=args.native_source.read_bytes()
native=native_bytes.decode('utf-8')
require(hashlib.sha256(native_bytes).hexdigest()==native_receipt['source_sha256'],'Native certificate input changed')
require(native_receipt['exit_code']==0,'Native certificate did not succeed')
native_shape='fn sum32_native(start_bytes: [bool; 32]) -> u8 {\n    '+body+'\n}'
require(native.count(native_shape)==1,'Native certificate differs from concrete fresh helper')
shutil.copytree(args.source,args.out,dirs_exist_ok=True)
(args.out/'verified/str/iter.rs').write_bytes(normalized.encode('utf-8'))
record={
 'status':'EXACT_FRESH_SOURCE_BRIDGE_CHECKED_PENDING_REFINER',
 'normalizer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'input':str(args.source/'verified/str/iter.rs'),'input_sha256':hashlib.sha256(source_bytes).hexdigest(),
 'normalized':str(args.out/'verified/str/iter.rs'),'normalized_sha256':hashlib.sha256(normalized.encode()).hexdigest(),
 'roundtrip_sha256':hashlib.sha256(roundtrip.encode()).hexdigest(),'roundtrip_identical':True,
 'sum_helper_sha256':hashlib.sha256(sum_helper.encode()).hexdigest(),'count_helper_sha256':hashlib.sha256(count_helper.encode()).hexdigest(),
 'native_source':str(args.native_source),'native_source_sha256':hashlib.sha256(native_bytes).hexdigest(),
 'native_receipt':str(args.native_receipt),'native_receipt_sha256':hashlib.sha256(native_receipt_bytes).hexdigest(),
 'native_certificate_exit':native_receipt['exit_code'],
 'trusted_boundary':'Exact two-helper extraction plus cross-tool fresh [bool;32] interface; no arbitrary IntoIter ownership premise.'}
args.receipt.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2))
