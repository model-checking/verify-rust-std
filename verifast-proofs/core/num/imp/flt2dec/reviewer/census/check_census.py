#!/usr/bin/env python3
"""Check exact function entries and the successful combined VeriFast result."""
import argparse
import json
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'replay'))
from check_inputs import HE,SEL,hash_file,req,selected_root

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checkout',required=True,type=Path)
    p.add_argument('--run',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    a=p.parse_args(); proof,s=selected_root(a.checkout); source=proof/s['candidate']
    capture=a.run/'census.stdout'
    log=capture.read_text(encoding='utf-8')
    req((a.run/'census.exit').read_text().strip()=='0','verbose verifier did not exit zero')
    req(re.findall(r'^0 errors found \((\d+) statements verified\)',log,re.M)==['5857'],'wrong successful combined-unit count')
    command=(a.run/'command.txt').read_text()
    req('-verbose 1' in command and not any(x in command for x in ('-trust_fn','-skip_specless_fns','-ignore_unwind_paths','-allow_assume')),
        'not the exact selected options plus verbose reporting')
    events=re.findall(r"^\s*[\d.]+s:\s+[^\r\n]+/verified/lib\.rs\((\d+),[^)]+\): Verifying function '([^']+)'\s*$",log,re.M)
    lines=source.read_text(encoding='utf-8').splitlines()
    rows=[]
    for target in s['targets']:
        region,name=target.split('::')
        decls=[i for i,l in enumerate(lines,1) if re.match(r'^\s*(?:pub\s+)?fn\s+'+re.escape(name)+r'(?=[<(])',l)]
        if region in ('grisu','dragon') and name in ('format_exact','format_shortest'):
            req(len(decls)==2,'ambiguous formatter declaration: '+target); intended=decls[0 if region=='grisu' else 1]
        else:
            req(len(decls)==1,'ambiguous declaration: '+target); intended=decls[0]
        qualified=name if region!='dragon' else f'dragon_{"exact" if name=="format_exact" else "shortest"}_body::{name}'
        matches=[ident for line,ident in events if int(line)==intended and ident==qualified]
        req(len(matches)==1,'missing or duplicate body verification event: '+target)
        rows.append({'target':target,'source_line':intended,'verified_function_event':matches[0],'event_count':1})
    req(len(rows)==12 and len({row['source_line'] for row in rows})==12,'denominator changed')
    result={'status':'PASS_LOCAL_EXACT_UNIT_WITH_12_NAMED_FUNCTION_EVENTS','commit':HE,'selection_sha256':SEL,
            'proof_sha256':s['candidate_sha256'],'stdout_sha256':hash_file(capture),
            'statements_in_combined_unit':5857,'named_targets':rows,
            'scope':'Named body events plus a successful combined proof. Not independent per-function runs or proof of imported contracts. Local verbose replay, not hosted CI.'}
    with a.output.open('x',encoding='utf-8',newline='\n') as f: json.dump(result,f,indent=2,sort_keys=True); f.write('\n')
    print(result['status'],len(rows))

if __name__=='__main__': main()
