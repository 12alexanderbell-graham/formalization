#!/usr/bin/env python3
"""Differential mutation test of the nanoda let-fvar patch (run 2026-12-09T2028Z).

For every `letE` node of a lean4export ndjson file, build local mutants of ONE occurrence (the path from a
declaration root to the let is copied, nothing shared is edited), and judge each mutant with three checkers:
the official Lean kernel (`leanchecker --from-export`, the oracle), upstream nanoda 7aa17cf, and nanoda 7aa17cf
with `scripts/external/nanoda_letfv.patch`. A mutant moves its declaration and every later declaration to the
end of the file (relative order kept), after the new expression nodes; an identity mutant controls that this
move alone changes no verdict.

Usage: mutate.py <export.ndjson> <out dir> <leanchecker> <nanoda upstream> <nanoda patched> [max per let] [max lets]
Writes <out dir>/results.tsv and prints a summary. Exit 1 if any checker accepts a mutant the oracle rejects,
or the patched build disagrees with the oracle in either direction.
"""
import json, os, subprocess, sys, tempfile, collections

exp, outdir, LC, NUP, NPT = sys.argv[1:6]
MAXPER = int(sys.argv[6]) if len(sys.argv) > 6 else 8
MAXLETS = int(sys.argv[7]) if len(sys.argv) > 7 else 0   # 0: every let; else a fixed-seed sample
os.makedirs(outdir, exist_ok=True)

lines = open(exp).read().splitlines()
expr = {}          # id -> (kind, payload dict)
expr_line = {}     # id -> line index
decls = []         # (line index, kind, payload)
names = {}         # name id -> (kind, payload)
for i, l in enumerate(lines):
    o = json.loads(l)
    if 'in' in o:
        k = [x for x in o if x != 'in'][0]; names[o['in']] = (k, o[k]); continue
    if 'ie' in o:
        k = [x for x in o if x != 'ie'][0]
        expr[o['ie']] = (k, o[k]); expr_line[o['ie']] = i
    elif any(k in o for k in ('thm', 'def', 'opaque', 'axiom', 'quot', 'inductive')):
        k = [x for x in o if x in ('thm', 'def', 'opaque', 'axiom', 'quot', 'inductive')][0]
        decls.append((i, k, o[k]))
NEXT0 = max(expr) + 1

def canon(kind, payload):
    return json.dumps({kind: payload}, sort_keys=True)
index = {canon(*v): k for k, v in expr.items()}

CH = {'app': ('fn', 'arg'), 'lam': ('type', 'body'), 'forallE': ('type', 'body'), 'letE': ('type', 'value', 'body'),
      'proj': ('struct',), 'mdata': ('expr',)}
BINDS = {('lam', 'body'), ('forallE', 'body'), ('letE', 'body')}

lb_cache = {}
def loose(e):
    """number of loose bound variables (max index + 1 not bound inside), iterative"""
    if e in lb_cache: return lb_cache[e]
    stack = [(e, False)]
    while stack:
        x, done = stack.pop()
        if x in lb_cache: continue
        k, p = expr[x]
        if k == 'bvar': lb_cache[x] = p + 1; continue
        if k not in CH: lb_cache[x] = 0; continue
        kids = [p[f] for f in CH[k]]
        if not done:
            stack.append((x, True)); stack.extend((c, False) for c in kids if c not in lb_cache); continue
        m = 0
        for f in CH[k]:
            v = lb_cache[p[f]]
            if (k, f) in BINDS: v = max(0, v - 1)
            m = max(m, v)
        lb_cache[x] = m
    return lb_cache[e]

class Builder:
    def __init__(self):
        self.new = []; self.nid = NEXT0; self.local = {}
    def mk(self, kind, payload):
        c = canon(kind, payload)
        if c in index: return index[c]
        if c in self.local: return self.local[c]
        i = self.nid; self.nid += 1; self.local[c] = i
        self.new.append(json.dumps({'ie': i, kind: payload}, sort_keys=True))
        return i

def rebuild(b, path, leaf):
    """path: list of (node id, field) from the root down to the edited child; leaf: new child id"""
    cur = leaf
    for nid, f in reversed(path):
        k, p = expr[nid]; q = dict(p); q[f] = cur
        cur = b.mk(k, q)
    return cur

# find, for each let, one occurrence: (decl idx, root field, path, binder depth at the let)
def name_str(i, memo={}):
    if i == 0: return ''
    if i in memo: return memo[i]
    k, p = names[i]; pre = name_str(p['pre'])
    memo[i] = (pre + '.' if pre else '') + (p['str'] if k == 'str' else str(p['i'])); return memo[i]

ONLY = os.environ.get('ONLY')   # restrict to lets in declarations whose name is ONLY or starts with ONLY + '.'
def find_paths():
    found = {}
    for di, (li, k, p) in enumerate(decls):
        if k not in ('thm', 'def', 'opaque'): continue
        if ONLY and not (name_str(p['name']) == ONLY or name_str(p['name']).startswith(ONLY + '.')): continue
        for rf in ('type', 'value'):
            root = p[rf]; seen = set(); stack = [(root, [], 0)]
            while stack:
                x, path, depth = stack.pop()
                if x in seen: continue
                seen.add(x)
                kk, pp = expr[x]
                if kk == 'letE' and x not in found: found[x] = (di, rf, path, depth)
                if kk in CH:
                    for f in CH[kk]:
                        stack.append((pp[f], path + [(x, f)], depth + (1 if (kk, f) in BINDS else 0)))
    return found

def subterm_sites(root, pred, maxn=3):
    """paths (relative) from root to nodes satisfying pred, also tracking binder depth"""
    out = []; seen = set(); stack = [(root, [], 0)]
    while stack and len(out) < maxn:
        x, path, d = stack.pop()
        if (x, d) in seen: continue
        seen.add((x, d))
        k, p = expr[x]
        if pred(x, k, p, d): out.append((path, x, d))
        if k in CH:
            for f in reversed(CH[k]):
                stack.append((p[f], path + [(x, f)], d + (1 if (k, f) in BINDS else 0)))
    return out

def instantiate(b, e, v, d=0):
    """e[bvar d := v] (v closed or with loose vars lifted is not handled: require v to have no loose bvars)"""
    k, p = expr[e] if e in expr else (None, None)
    if loose(e) <= d: return e
    if k == 'bvar':
        return v if p == d else b.mk('bvar', p - 1 if p > d else p)
    q = dict(p)
    for f in CH[k]:
        q[f] = instantiate_any(b, p[f], v, d + (1 if (k, f) in BINDS else 0))
    return b.mk(k, q)

def instantiate_any(b, e, v, d):
    if e >= NEXT0: raise ValueError('new node')
    return instantiate(b, e, v, d)

def mutants_for(L, info):
    di, rf, path, depth = info
    k, p = expr[L]
    out = []
    def add(name, newL_builder):
        b = Builder()
        try:
            newL = newL_builder(b)
        except ValueError:
            return
        if newL is None: return
        root = rebuild(b, path, newL) if path else newL
        out.append((name, b, di, rf, root))
    add('identity', lambda b: L)
    add('nondep-flip', lambda b: b.mk('letE', {**p, 'nondep': not p['nondep']}))
    # value: natural-number literals inside the value
    for sp, nl, _ in subterm_sites(p['value'], lambda x, kk, pp, d: kk == 'natVal'):
        n = int(expr[nl][1])
        for m in (n + 1, n - 1):
            if m < 0: continue
            add(f'value-lit {n}->{m}', lambda b, sp=sp, m=m: b.mk('letE', {**p, 'value': rebuild(b, sp, b.mk('natVal', str(m)))}))
    # value: another let's value with the same declared type, closed
    others = [y for y, (kk, pp) in expr.items() if kk == 'letE' and y != L and pp['type'] == p['type']
              and pp['value'] != p['value'] and loose(pp['value']) == 0]
    for y in others[:2]:
        add(f'value-swap from {y}', lambda b, y=y: b.mk('letE', {**p, 'value': expr[y][1]['value']}))
    # type: another closed let type
    tys = sorted({pp['type'] for y, (kk, pp) in expr.items() if kk == 'letE' and pp['type'] != p['type'] and loose(pp['type']) == 0})
    for t in tys[:2]:
        add(f'type-swap to {t}', lambda b, t=t: b.mk('letE', {**p, 'type': t}))
    # body: literals inside the body
    for sp, nl, _ in subterm_sites(p['body'], lambda x, kk, pp, d: kk == 'natVal', 2):
        n = int(expr[nl][1])
        add(f'body-lit {n}->{n+1}', lambda b, sp=sp, n=n: b.mk('letE', {**p, 'body': rebuild(b, sp, b.mk('natVal', str(n + 1)))}))
    # body: redirect one use of the let variable to the next enclosing binder (exists when depth > 0)
    if depth > 0:
        for sp, bv, d in subterm_sites(p['body'], lambda x, kk, pp, d: kk == 'bvar' and pp == d, 2):
            add(f'var-redirect at depth {d}', lambda b, sp=sp, d=d: b.mk('letE', {**p, 'body': rebuild(b, sp, b.mk('bvar', d + 1))}))
    # inline: replace the let by its body with the value substituted (meaning-preserving; all should accept)
    if loose(p['value']) == 0:
        add('inline', lambda b: instantiate(b, p['body'], p['value'], 0))
    return out[:MAXPER + 2]

def write_mutant(path, b, di, rf, root):
    li, k, p = decls[di]
    q = dict(p); q[rf] = root
    later = {d[0] for d in decls[di + 1:]}
    with open(path, 'w') as f:
        for i in range(li):
            f.write(lines[i] + '\n')
        for i in range(li + 1, len(lines)):
            if i not in later: f.write(lines[i] + '\n')
        for nl in b.new: f.write(nl + '\n')
        f.write(json.dumps({k: q}, sort_keys=True) + '\n')
        for i in sorted(later): f.write(lines[i] + '\n')

CFG = '''{ "export_file_path": "%s", "use_stdin": false, "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true, "print_success_message": true, "num_threads": 1 }'''

def run(cmd, timeout=120):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return r.returncode, (r.stdout + r.stderr)
    except subprocess.TimeoutExpired:
        return 124, 'timeout'

def verdict_nanoda(bin_, f):
    cfg = f + '.json'
    open(cfg, 'w').write(CFG % f)
    rc, out = run([bin_, cfg])
    ok = rc == 0 and 'no typechecker errors' in out
    if ok: return 'OK', ''
    if rc in (-9, 137): return 'KILLED', f'rc={rc}'
    first = next((l for l in out.splitlines() if 'panicked' in l or 'rror' in l), out.strip()[-120:])
    return ('TIME' if rc == 124 else 'REJ'), first[:140]

def verdict_lean(f):
    rc, out = run([LC, '--from-export', f])
    if rc == 0 and 'accepts' in out: return 'OK', ''
    if rc in (-9, 137): return 'KILLED', f'rc={rc}'
    return ('TIME' if rc == 124 else 'REJ'), out.strip().splitlines()[-1][:140] if out.strip() else f'rc={rc}'

def decl_name(di):
    return decls[di][2].get('name')

found = find_paths()
rows = []; summ = collections.Counter(); alarms = []
tmp = tempfile.mkdtemp(dir=outdir)
import random
LETS = sorted(found)
if MAXLETS and len(LETS) > MAXLETS: LETS = sorted(random.Random(20261209).sample(LETS, MAXLETS))
for n_done, L in enumerate(LETS):
    if n_done % 25 == 0: print(f'progress: {n_done}/{len(LETS)} lets, {len(rows)} mutants, {len(alarms)} disagreements', flush=True)
    for name, b, di, rf, root in mutants_for(L, found[L]):
        f = os.path.join(tmp, 'm.ndjson')
        write_mutant(f, b, di, rf, root)
        o, oe = verdict_lean(f)
        u, ue = verdict_nanoda(NUP, f)
        t, te = verdict_nanoda(NPT, f)
        rows.append((L, di, rf, name, o, u, t, oe, ue, te))
        summ[(name.split()[0], o, u, t)] += 1
        bad = (t == 'OK' and o != 'OK') or (u == 'OK' and o != 'OK') or (t != u) or (o == 'OK' and t != 'OK')
        if bad or (name == 'identity' and o != 'OK'):
            alarms.append(rows[-1])
            os.rename(f, os.path.join(outdir, f'alarm_{L}_{len(alarms)}.ndjson'))
with open(os.path.join(outdir, 'results.tsv'), 'w') as f:
    f.write('let\tdecl_line\troot\tmutation\tofficial\tupstream\tpatched\tofficial_msg\tupstream_msg\tpatched_msg\n')
    for r in rows:
        f.write('\t'.join(str(x) for x in (r[0], decls[r[1]][0], *r[2:])) + '\n')
print(f'lets with an occurrence: {len(found)}; mutants: {len(rows)}')
print('mutation\tofficial\tupstream\tpatched\tcount')
for k, v in sorted(summ.items()):
    print('\t'.join(k) + f'\t{v}')
print(f'disagreements (any checker vs oracle, or patched vs upstream): {len(alarms)}')
for a in alarms[:40]:
    print('ALARM', a)
sys.exit(1 if any((a[6] == 'OK' and a[4] != 'OK') or (a[4] == 'OK' and a[6] != 'OK') for a in alarms) else 0)
