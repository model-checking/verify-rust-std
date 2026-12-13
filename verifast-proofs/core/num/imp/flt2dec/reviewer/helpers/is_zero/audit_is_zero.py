"""Replay scoped #850 Big64x20::is_zero observations; optionally re-extract them."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_aarch64 import (CORE_ARCHIVE_SHA, CORE_OBJECT_SHA, FAIL, SYMBOL,
                           check_native, disassembly_words)
from check_llvm import check_llvm, smt
from replay_caller import HEAD, NIGHTLY, RUST_ARGS, checked_repo, env_for, must, offline_nonroot, sha

ROOT = Path(__file__).resolve().parent
OBS = ROOT / 'observations'
ARCHIVE = 'libcore-6bee545c019cdfef.rlib'
BITCODE_SHA = '96e29a56c4132ab73f10a2f65cc9dc0fd429df71461e06a970bda5d0b18f2de4'
DRAGON = '_RNvNtCsfrVlngmbLfR_14correspondence17dragon_exact_body12format_exact'
TARGET = 'aarch64-unknown-linux-gnu'
HOST = 'x86_64-unknown-linux-gnu'
CAPTURE_PINS = {
    'compiler.txt': '95192093e80ce8e52460a8505d2272c57922dff8235fdf8e09c4b978bf6328a7',
    'exact_disassembly.txt': '6646feff018d7ddac868e1de862a0a543a10810fada6037b0ae0f30ecba99b25',
    'fail.attributes.txt': '29688d39a478df2ee49510b07f45b3201b175f872dae03d226220b7701b75fee',
    'is_zero.exact.ll': '90ed81dd5cc36d946d9c4e469b349d0464fd15f736f89b56759b1d5fa4c67090',
    'layouts.txt': '1f455c95f3cd79bc43c3f52baec0aeac79fddb37bf3ec5d4bcecc9f123ef7499',
    'callers.json': 'b8ab31bfa8a5f59f415afceb4eb952f44f0c3ff76ce118e148ac7c49d55f74e3',
    'fail.header.ll': '70d20e8e0b6e50973bbc5b77a53435cf678fecfc556570e1fef9db131d2eca9b',
}


def check_captures():
    actual = {f.name for f in OBS.iterdir() if f.is_file() and not f.is_symlink()}
    must(actual == CAPTURE_PINS.keys(), f'unexpected capture inventory: {actual ^ CAPTURE_PINS.keys()}')
    for name, digest in CAPTURE_PINS.items():
        must(sha(OBS/name) == digest, f'capture identity mismatch: {name}')


def definition(ir, symbol):
    rows = ir.splitlines(keepends=True)
    starts = [i for i, row in enumerate(rows) if row.startswith('define ') and '@'+symbol+'(' in row]
    must(len(starts) == 1, f'expected exactly one definition for {symbol}')
    i, = starts
    j = next(idx for idx in range(i+1, len(rows)) if rows[idx].strip() == '}')
    return ''.join(rows[i:j+1])


def extract_caller(ir):
    body = definition(ir, DRAGON)
    calls = [l.strip() for l in body.splitlines() if '@'+SYMBOL+'(' in l]
    decl = [l for l in ir.splitlines() if l.startswith('declare ') and '@'+SYMBOL+'(' in l]
    must(len(calls) == len(decl) == 1, 'unique selected Dragon call/declaration required')
    return {'header': body.splitlines()[0], 'call': calls[0], 'declaration': decl[0]}


def check_caller_capture(rows):
    must(set(rows) == {'o0/original','o0/candidate','o2/original','o2/candidate'}, 'caller capture roles changed')
    for role, f in rows.items():
        opt = role[:2]
        must(set(f) == {'header','call','declaration'} and
             f['header'].startswith('define hidden void @'+DRAGON+'('), 'wrong Dragon function')
        must(re.fullmatch(r'%[A-Za-z0-9._]+ = call (?:noundef )?zeroext i1 @'+re.escape(SYMBOL)+r'\(ptr .*\)', f['call'])
             and f['call'].endswith(' %mant)') and (' align 8 ' in f['call']), 'wrong selected call or receiver')
        must(f['declaration'].startswith('declare ') and 'zeroext i1 @'+SYMBOL+'(' in f['declaration'],
             'wrong extern declaration')
        if opt == 'o2':
            for line in (f['call'], f['declaration']):
                must('readonly align 8' in line and 'dereferenceable(168)' in line, 'wrong optimized receiver ABI')
    for opt in ('o0','o2'):
        left, right = (rows[f'{opt}/{r}']['call'].split(' = ',1)[1] for r in ('original','candidate'))
        must(left == right, 'same leaf symbol but changed native call signature/operand')


def check_fail_header():
    s = (OBS/'fail.header.ll').read_text(encoding='utf-8').strip()
    must(s.startswith('define void @'+FAIL+'(') and re.search(r'\) unnamed_addr #20 ', s)
         and s.endswith('{'), 'failure symbol does not bind to recorded noreturn attribute')


def reextract(repo, compiler, callers):
    offline_nonroot()
    proof, selection, _ = checked_repo(repo)
    tool = compiler/'rustup/toolchains'/f'{NIGHTLY}-{HOST}'
    llvm = tool/'lib/rustlib'/HOST/'bin'
    core = tool/'lib/rustlib'/TARGET/'lib'/ARCHIVE
    rm = core.with_suffix('.rmeta')
    for p in (tool/'bin/rustc', tool/'lib/libLLVM.so.23.1-rust-1.100.0-nightly', core, rm,
              *(llvm/x for x in ('llvm-ar','llvm-objdump','llvm-objcopy','llvm-dis'))):
        must(sha(p) == selection['toolchain_files_sha256'][p.relative_to(compiler).as_posix()],
             f'compiler input differs: {p.name}')
    must(sha(core) == CORE_ARCHIVE_SHA, 'official linked archive identity differs')
    env = env_for(compiler)

    def run(*cmd, cwd):
        r = subprocess.run([str(x) for x in cmd], cwd=cwd, env=env, capture_output=True, timeout=180)
        must(r.returncode == 0, f'{Path(cmd[0]).name} exit {r.returncode}: {r.stderr[-3500:].decode(errors="replace")}')
        return r.stdout

    with tempfile.TemporaryDirectory(prefix='ch28-is-zero-native-') as name:
        t = Path(name)
        rustc = tool/'bin/rustc'
        must(run(rustc, '-Vv', cwd=t) == (OBS/'compiler.txt').read_bytes(), 'wrong rustc version observation')
        members = [x for x in run(llvm/'llvm-ar','t',core,cwd=t).decode().splitlines() if x.endswith('.rcgu.o')]
        must(len(members) == 1, 'expected a single selected target object')
        (t/'core.o').write_bytes(run(llvm/'llvm-ar','p',core,members[0],cwd=t))
        must(sha(t/'core.o') == CORE_OBJECT_SHA, 'extracted archive member identity differs')
        disasm = run(llvm/'llvm-objdump','--disassemble-symbols='+SYMBOL,'--reloc','core.o',cwd=t)
        must(disasm == (OBS/'exact_disassembly.txt').read_bytes(), 'regenerated relocatable disassembly drift')
        run(llvm/'llvm-objcopy','--dump-section', '.text.'+SYMBOL+'=leaf.bin','core.o','scratch.o',cwd=t)
        must((t/'leaf.bin').read_bytes() == disassembly_words(disasm.decode())[0], 'regenerated .text leaf differs')
        run(llvm/'llvm-objcopy','--dump-section','.llvmbc=core.bc','core.o','scratch2.o',cwd=t)
        must(sha(t/'core.bc') == BITCODE_SHA, 'selected embedded LLVM bitcode hash differs')
        run(llvm/'llvm-dis','core.bc','-o','core.ll',cwd=t)
        ir = (t/'core.ll').read_text(encoding='utf-8')
        must(definition(ir,SYMBOL).encode() == (OBS/'is_zero.exact.ll').read_bytes(), 'embedded leaf LLVM body drift')
        must(definition(ir,FAIL).splitlines()[0] == (OBS/'fail.header.ll').read_text(encoding='utf-8').strip(),
             'embedded failure declaration drift')
        attrs = '\n'.join(l for l in ir.splitlines() if l.startswith(('attributes #20 =','attributes #51 =')))+'\n'
        must(attrs.encode() == (OBS/'fail.attributes.txt').read_bytes(), 'embedded failure attributes drift')

        (t/'observe.rs').write_text('#![feature(num_internals, core_private_bignum)]\n'
            'use core::num::imp::bignum::Big64x20;\n'
            '#[unsafe(no_mangle)] pub fn observe_real_zero(b: &Big64x20) -> bool { b.is_zero() }\n',
            encoding='utf-8', newline='\n')
        layouts = run(rustc,'--crate-name','observe','--crate-type=lib','--emit=llvm-ir',
                       *RUST_ARGS.split(),'-Copt-level=3','-Zprint-type-sizes','-o','layout.ll','observe.rs',cwd=t)
        lines = layouts.decode().splitlines()
        name_prefix = 'print-type-size type: '+chr(96)+'core::num::imp::bignum::Big64x20'+chr(96)
        i, = (i for i,l in enumerate(lines) if l.startswith(name_prefix))
        must('\n'.join(lines[i:i+3])+'\n' == (OBS/'layouts.txt').read_text(encoding='utf-8'),
             'regenerated Big64x20 layout differs')

        for opt in (0,2):
            for role, path in (('original',proof/'original/lib.rs'),('candidate',proof/'verified/lib.rs')):
                d = t/f'o{opt}-{role}'; d.mkdir()
                run(rustc,path,'--crate-name','correspondence','--crate-type=lib','--emit=llvm-ir=unit.ll',
                    '-C','codegen-units=1','-C','link-dead-code',f'-Copt-level={opt}',*RUST_ARGS.split(),cwd=d)
                regen = extract_caller((d/'unit.ll').read_text(encoding='utf-8'))
                must(regen == callers[f'o{opt}/{role}'], f'regenerated exact call capture differs: O{opt} {role}')
    return {'status': 'PASS_REEXTRACTED_OFFICIAL_ARCHIVE_AND_FOUR_CURRENT_CALL_SITES',
            'rlib_sha256':CORE_ARCHIVE_SHA, 'object_sha256':CORE_OBJECT_SHA, 'bitcode_sha256':BITCODE_SHA,
            'source_compilations':4,'target_code_executed':False}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    solver = p.add_mutually_exclusive_group()
    solver.add_argument('--solver', type=Path, help='official pinned Linux libz3.so')
    solver.add_argument('--z3-exe', type=Path, help='reviewer-provided compatible Z3 CLI')
    p.add_argument('--repo', type=Path, help='read-only public #850 checkout; validate the exact caller/model bytes')
    p.add_argument('--compiler-root', type=Path, help='selected_compiler; re-extract and compile the four pinned call sites')
    p.add_argument('--emit-smt2', type=Path, help='optional fresh destination for generated SMT-LIB query')
    a = p.parse_args()
    if a.compiler_root is not None and a.repo is None:
        p.error('--compiler-root requires --repo')
    check_captures()
    callers = json.loads((OBS/'callers.json').read_text(encoding='utf-8'))
    check_caller_capture(callers)
    check_fail_header()
    native = check_native(OBS)
    llvm = check_llvm(OBS, a.solver, a.z3_exe)
    if a.emit_smt2:
        with a.emit_smt2.open('xb') as f:
            f.write(smt()[0].encode())
    local_repo = 'NOT_RUN_NO_CHECKOUT'
    regeneration = {'status':'NOT_RUN_CHECKED_STORED_CAPTURE_ONLY'}
    if a.repo is not None:
        checked_repo(a.repo)
        local_repo = 'PASS_EXACT_PINNED_PROOF_AND_MODEL_BYTES'
    if a.compiler_root is not None:
        regeneration = reextract(a.repo, a.compiler_root.resolve(), callers)
    print(json.dumps({'status':'PASS_IS_ZERO_REVIEWER_LANE', 'public_head_reference':HEAD,
                      'checked_capture_call_sites':len(callers),'native':native,'llvm':llvm,
                      'checkout_binding':local_repo,'fresh_regeneration':regeneration,
                      'model_use_boundary':'Separate replay_caller.py checks use; the main proof keeps an imported contract.'},
                     indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
