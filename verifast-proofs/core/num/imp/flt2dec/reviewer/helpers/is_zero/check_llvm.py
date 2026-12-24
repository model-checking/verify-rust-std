"""Independent exact-body/bitvector invariant check for embedded core LLVM."""
import ctypes
import hashlib
from pathlib import Path
import re
import subprocess


def sha(b): return hashlib.sha256(b).hexdigest()
def need(condition, why):
    if not condition: raise ValueError(why)


def exact_body(raw):
    body = raw.decode().splitlines()[1:-1]
    ops = [re.split(r', !\w+ !\d+|; preds =', line.strip(), 1)[0].strip()
           for line in body if line.strip()]
    checks = [r'tail call void @llvm.experimental.noalias.scope.decl\(metadata !\d+\)',
              '%2 = getelementptr inbounds nuw i8, ptr %0, i64 160',
              '%3 = load i64, ptr %2, align 8', '%4 = icmp ult i64 %3, 21',
              'br i1 %4, label %6, label %5', '5:',
              r'tail call void @_RNvNtNtCs5ZhkG3cinP0_4core5slice5index16slice_index_fail\(i64 noundef 0, i64 noundef %3, i64 noundef 20, ptr noalias nofree noundef readonly align 8 captures\(address, read_provenance\) dereferenceable\(24\) @anon\.[a-f0-9]+\.92\) #51',
              'unreachable', '6:', '%7 = getelementptr inbounds nuw [8 x i8], ptr %0, i64 %3',
              'br label %8', '8:', '%9 = phi ptr [ %12, %11 ], [ %0, %6 ]',
              '%10 = icmp eq ptr %9, %7', 'br i1 %10, label %15, label %11', '11:',
              '%12 = getelementptr inbounds nuw i8, ptr %9, i64 8',
              '%13 = load i64, ptr %9, align 8', '%14 = icmp eq i64 %13, 0',
              'br i1 %14, label %8, label %15', '15:', 'ret i1 %10']
    need(len(ops)==len(checks), f'Embedded code shape changed: {len(ops)} vs {len(checks)}')
    for i, (op, expect) in enumerate(zip(ops,checks)):
        ok = re.fullmatch(expect,op) is not None if i in (0,6) else op == expect
        need(ok, f'Unmodeled LLVM op: {op}')
    return ops


def prefix(k):
    # 20 is physical limb capacity, not a bound on the caller's digit loop.
    clauses = [f'(=> (bvult (_ bv{i} 64) {k}) (= (select A (_ bv{i} 64)) (_ bv0 64)))' for i in range(20)]
    return '(and '+ ' '.join(clauses) +')'


def smt():
    live = '(bvult N (_ bv21 64))'
    head = f'(and {live} (bvule I N) {prefix("I")})'
    step = f'(and {head} (distinct I N))'
    idx = '(bvadd I (_ bv1 64))'
    off = '(bvshl I (_ bv3 64))'
    next_off = f'(bvadd {off} (_ bv8 64))'
    end = '(bvshl N (_ bv3 64))'
    zero = '(= (select A I) (_ bv0 64))'
    cases = {
        'entry_prefix_empty': f'(not {prefix("(_ bv0 64)")})',
        'pointer_equality_exact_on_live_domain': f'(and {head} (xor (= {off} {end}) (= I N)))',
        'next_address_is_aligned_and_read_inside_prefix': f'(and {step} (not (and (bvult I N) (= (bvand {off} (_ bv7 64)) (_ bv0 64)) (bvult {off} {next_off}) (bvule {next_off} {end}) (bvule {end} (_ bv160 64)))))',
        'zero_read_reestablishes_prefix_and_progress': f'(and {step} {zero} (not (and (bvule {idx} N) (bvult (bvsub N {idx}) (bvsub N I)) {prefix(idx)})))',
        'nonzero_read_refutes_full_active_zero': f'(and {step} (not {zero}) {prefix("N")})',
        'terminal_true_requires_all_active_zero': f'(and {head} (= I N) (not {prefix("N")}))',
        'oversized_guard_excludes_every_size_above_twenty': f'(and (bvugt N (_ bv20 64)) {live})',
    }
    text = ['(set-logic QF_AUFBV)','(declare-const N (_ BitVec 64))','(declare-const I (_ BitVec 64))','(declare-const A (Array (_ BitVec 64) (_ BitVec 64)))']
    for name,p in cases.items():
        text.extend([f'(echo "{name}")','(push)',f'(assert {p})','(check-sat)','(pop)'])
    return '\n'.join(text)+'\n', list(cases)


def check_z3(path, script):
    need(sha(path.read_bytes())=='1837668dc531d14b3a4fffc0b690b77929d29c41868f98a89686f5ff64da95ea','Wrong pinned solver')
    lib=ctypes.CDLL(str(path))
    p=ctypes.c_void_p
    lib.Z3_mk_config.restype=p
    lib.Z3_mk_context.argtypes=[p]; lib.Z3_mk_context.restype=p
    lib.Z3_eval_smtlib2_string.argtypes=[p,ctypes.c_char_p]; lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    lib.Z3_del_context.argtypes=[p]; lib.Z3_del_config.argtypes=[p]
    cfg=lib.Z3_mk_config(); ctx=lib.Z3_mk_context(cfg); lib.Z3_del_config(cfg)
    try:
        return lib.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip()
    finally:
        lib.Z3_del_context(ctx)


def check_llvm(root, solver=None, z3_exe=None):
    raw=(root/'is_zero.exact.ll').read_bytes()
    need(sha(raw)=='90ed81dd5cc36d946d9c4e469b349d0464fd15f736f89b56759b1d5fa4c67090', 'embedded body hash differs')
    ops=exact_body(raw); code,names=smt()
    need(sha(code.encode())=='44cc9f5ab55778a54a5bce7678f6a8391c590eb9d06127e178d183db1dc2f439', 'generated proof query drift')
    result=None
    result_mode='NOT_RUN_NO_SOLVER_SELECTED'
    if solver is not None:
        result=check_z3(solver.resolve(), code)
        result_mode='PINNED_Z3_SHARED_LIBRARY'
    elif z3_exe is not None:
        p=subprocess.run([str(Path(z3_exe).resolve()), '-in', '-smt2'], input=code.encode(),
                         capture_output=True, timeout=60, check=True)
        need(not p.stderr, 'standalone Z3 stderr is not empty')
        result=p.stdout.decode().strip()
        result_mode='REVIEWER_SUPPLIED_Z3_CLI_NOT_PINNED'
    if result is not None:
        expected='\n'.join(f'{name}\nunsat' for name in names)
        need(result==expected,(result,expected))
    return {'status':'PASS_SHIPPED_LLVM_IS_ZERO_INVARIANT' if result is not None else 'PASS_IR_SHAPE_SMT_NOT_RUN',
        'solver_mode':result_mode, 'embedded_body_sha256':sha(raw),
        'checked_ir_records':len(ops), 'query_sha256':sha(code.encode()), 'unsat_obligations':names if result is not None else [],
        'boundary':'Exact normalized LLVM shape and scalar/active-prefix invariants, not global LLVM or Rust semantics.'}
