#!/usr/bin/env python3
"""Require exact semantic rejections on the repaired CH22 proof profile."""
import argparse, hashlib, json, shutil, subprocess, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def tree(path): return {str(p.relative_to(path)): sha(p) for p in path.rglob('*.rs')}
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ['verifast', 'candidate', 'clients', 'safety', 'pattern', 'output']:
        ap.add_argument('--'+arg, required=True, type=Path)
    a = ap.parse_args()
    for arg in vars(a): setattr(a, arg, getattr(a, arg).resolve())
    if a.output.exists(): raise ValueError('Use a fresh output directory')
    a.output.mkdir(parents=True)
    baseline = a.candidate/'proof'
    assert sha(baseline/'verified/str/iter.rs') == '6ec8a6ba0189d414a8708ca5b8af25fb949d3224752e78e38bac080625ea9571'
    assert sha(a.candidate/'pattern.rsspec') == '062fccc23635bae1edad9f3f371777ef42dd8fa056d850cc2c75a13ed809420f'
    cases = json.loads((HERE/'CASES.json').read_text()); results = []
    for c in cases + [{'name':'false_after_composed_result', 'error':'Cannot prove false.'}]:
        out=a.output/c['name']; out.mkdir(); proof=out/'proof'
        source=baseline if 'file' in c else a.clients/'proof'
        shutil.copytree(source,proof)
        if 'file' in c:
            assert sha(HERE/c['file']) == c['sha256']
            shutil.copy2(HERE/c['file'],proof/c['relative']); focus=c['focus']
        else:
            p=proof/'verified/str/composed_clients.rs'; text=p.read_text()
            at=text.index('fn constructed_split_steps'); start=text.index('    iterator_take_step(it)',at)
            text=text[:start]+text[start:].replace('    iterator_take_step(it)',
                '    let result = iterator_take_step(it);\n    //@ assert false;\n    result',1)
            p.write_text(text); focus='verified/str/composed_clients.rs:'+str(text[:at].count('\n')+1)
        before=tree(proof)
        rust=f'--edition 2024 -C target-feature=-neon -C panic=unwind -C debug-assertions=on --extern safety={a.safety} --extern ch22_pattern={a.pattern} -L dependency={a.safety.parent}'
        cmd=[str(a.verifast),'-verbose','1','-rustc_args',rust,'-extern_spec',f'ch22_pattern={a.candidate}/pattern.rsspec',
             '-skip_specless_fns','-allow_assume','-track_ref_mut','-native_projection_identity',
             '-allow_dead_code','-focus',focus,'verified/lib.rs']
        start=time.monotonic()
        with (out/'verifier.log').open('wb') as log:
            run=subprocess.run(cmd,cwd=proof,stdout=log,stderr=subprocess.STDOUT,timeout=120)
        text=(out/'verifier.log').read_text(errors='replace')
        assert before == tree(proof), 'Executed control changed'
        ok=run.returncode != 0 and c['error'] in text and ('note: Verifying function' in text or 'Function prototype implementation check' in text)
        record={'name':c['name'],'matched_expected_rejection':ok,'exit_code':run.returncode,
                'seconds':time.monotonic()-start,'expected_error':c['error'],'command':cmd,
                'proof_sources':before,'log_sha256':sha(out/'verifier.log'),
                'diagnostic_focus_only':True,'error_lines':[l for l in text.splitlines() if 'error:' in l]}
        (out/'RECEIPT.json').write_text(json.dumps(record,indent=2)+'\n'); results.append(record)
    summary={'status':'PASS' if all(r['matched_expected_rejection'] for r in results) else 'FAIL',
             'matched':sum(r['matched_expected_rejection'] for r in results),'total':len(results),
             'verifier_sha256':sha(a.verifast),'results':results}
    (a.output/'SUMMARY.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary['status'], summary['matched'], '/', summary['total'])
    if summary['status'] != 'PASS': raise SystemExit(1)
if __name__ == '__main__': main()
