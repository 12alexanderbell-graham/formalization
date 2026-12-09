#!/usr/bin/env python3
"""Run upstream nanoda 7aa17cf and the let-fvar-patched build on built Lean Kernel Arena tests (run 2026-12-09T2028Z).

Usage: arena_run.py <arena _build/tests dir> <nanoda upstream> <nanoda patched> <out tsv> [timeout s]
Config as the arena's nanoda checker (all axioms permitted, nat and string extensions), one thread.
Expected outcome from each test's .stats.json (accept / reject / either). Prints per-build scores and every
test where the two builds differ.
"""
import json, os, subprocess, sys, glob, collections
root, NUP, NPT, out = sys.argv[1:5]
TO = int(sys.argv[5]) if len(sys.argv) > 5 else 120
CFG = {"use_stdin": False, "nat_extension": True, "string_extension": True, "unpermitted_axiom_hard_error": False,
       "unsafe_permit_all_axioms": True, "num_threads": 1, "stack_size_bytes": 268435456, "print_success_message": True}

def judge(bin_, f):
    cfg = f + '.cfg.json'
    json.dump({**CFG, "export_file_path": f}, open(cfg, 'w'))
    try:
        r = subprocess.run([bin_, cfg], capture_output=True, text=True, timeout=TO)
        rc, txt = r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        rc, txt = 124, 'timeout'
    os.remove(cfg)
    if rc == 0 and 'no typechecker errors' in txt: return 'accepted'
    if rc == 124: return 'timeout'
    return 'rejected'

rows = []
files = sorted(f for f in glob.glob(os.path.join(root, '**', '*.ndjson'), recursive=True) if '/work/' not in f)
for f in files:
    st = f[:-len('.ndjson')] + '.stats.json'
    exp = json.load(open(st)).get('outcome', '?') if os.path.exists(st) else '?'
    u = judge(NUP, f); p = judge(NPT, f)
    rows.append((os.path.relpath(f, root), exp, u, p))
    print(*rows[-1], sep='\t', flush=True)

def ok(exp, v):
    return exp == 'either' and v != 'timeout' or (exp == 'accept' and v == 'accepted') or (exp == 'reject' and v == 'rejected')
with open(out, 'w') as fo:
    fo.write('test\texpected\tupstream\tpatched\n')
    for r in rows: fo.write('\t'.join(r) + '\n')
for i, name in ((2, 'upstream 7aa17cf'), (3, 'patched')):
    c = collections.Counter((r[1], r[i]) for r in rows)
    good = sum(1 for r in rows if ok(r[1], r[i]))
    print(f'{name}: {good}/{len(rows)} as expected; ' + ', '.join(f'{k[0]}->{k[1]}: {v}' for k, v in sorted(c.items())))
diff = [r for r in rows if r[2] != r[3]]
print(f'tests where the builds differ: {len(diff)}')
for r in diff: print('DIFF', *r, sep='\t')
wrong_reject = [r for r in rows if r[1] == 'reject' and r[3] == 'accepted']
print(f'patched accepts a reject test: {len(wrong_reject)}')
for r in wrong_reject: print('UNSOUND?', *r, sep='\t')
