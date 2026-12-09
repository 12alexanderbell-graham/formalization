#!/usr/bin/env python3
"""Mutation test of the nanoda let-fvar patch on ONE declaration of a large export (run 2026-12-09T2028Z).

Built for O6 (OpenAI's SquareDifference): the export of `OAI.SquareDifference.source_ordered_contraction` is millions
of lines, upstream nanoda runs out of memory on it, and the official kernel takes minutes. So: expression lines are
read on demand (byte offsets), new nodes are deduplicated against every existing node through a sorted array of
64-bit hashes of their canonical JSON (nanoda's parser rejects a duplicate node under a new index), each mutant is
judged first by the patched nanoda, and the official kernel (`leanchecker --from-export`) is run on every mutant the
patched build accepts (a soundness question) and on a sample of those it rejects (completeness).

Usage: mutate_big.py <export> <decl name> <out dir> <leanchecker> <nanoda patched> [max lets] [official on rejects: n]
"""
import json, os, sys, subprocess, hashlib, random, collections, time
import numpy as np

exp, target, outdir, LC, NPT = sys.argv[1:6]
MAXLETS = int(sys.argv[6]) if len(sys.argv) > 6 else 30
OFF_REJ = int(sys.argv[7]) if len(sys.argv) > 7 else 3
os.makedirs(outdir, exist_ok=True)
log = open(os.path.join(outdir, 'log.txt'), 'a')
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); log.write(s + '\n'); log.flush()

def canon(kind, payload):
    return json.dumps({kind: payload}, sort_keys=True, separators=(',', ':'))
def h64(s):
    return int.from_bytes(hashlib.blake2b(s.encode(), digest_size=8).digest(), 'little', signed=True)

# pass 1: offsets of expression lines, names, declaration lines, hash index
t0 = time.time()
offs = []; hashes = []; names = {}; decl_lines = []  # (line no, byte offset)
DECL = ('thm', 'def', 'opaque', 'axiom', 'quot', 'inductive')
with open(exp, 'rb') as f:
    ln = 0
    while True:
        off = f.tell(); raw = f.readline()
        if not raw: break
        if raw.startswith(b'{"ie"') or b'"ie":' in raw[:12] or (raw.startswith(b'{"') and b'"ie":' in raw):
            o = json.loads(raw)
            if 'ie' in o:
                k = [x for x in o if x != 'ie'][0]
                assert o['ie'] == len(offs), (o['ie'], len(offs))
                offs.append(off); hashes.append(h64(canon(k, o[k])))
                ln += 1; continue
        if raw.startswith(b'{"in"') or b'"in":' in raw[:8]:
            o = json.loads(raw)
            if 'in' in o:
                k = [x for x in o if x != 'in'][0]; names[o['in']] = (k, o[k]); ln += 1; continue
        if any(raw.startswith(('{"%s"' % d).encode()) for d in DECL):
            decl_lines.append((ln, off))
        ln += 1
NEXT0 = len(offs)
offs = np.array(offs, dtype=np.int64)
hs = np.array(hashes, dtype=np.int64); del hashes
order = np.argsort(hs, kind='stable'); hs_sorted = hs[order]
say(f'pass 1: {ln} lines, {NEXT0} exprs, {len(names)} names, {len(decl_lines)} declarations, {time.time()-t0:.0f} s')

fh = open(exp, 'rb')
cache = {}
def node(i):
    if i in cache: return cache[i]
    fh.seek(int(offs[i])); o = json.loads(fh.readline())
    k = [x for x in o if x != 'ie'][0]
    cache[i] = (k, o[k]); return cache[i]

def name_str(i, memo={}):
    if i == 0: return ''
    if i in memo: return memo[i]
    k, p = names[i]
    pre = name_str(p['pre'])
    s = (pre + '.' if pre else '') + (p['str'] if k == 'str' else str(p['i']))
    memo[i] = s; return s

# find the target declaration line
tline = None
with open(exp, 'rb') as f:
    for dl, off in decl_lines:
        f.seek(off); o = json.loads(f.readline())
        k = [x for x in o][0]
        if k in ('thm', 'def', 'opaque') and name_str(o[k]['name']) == target:
            tline = (dl, off, k, o[k])
say('target:', target, 'line', tline[0] if tline else None, 'kind', tline[2] if tline else None)
assert tline, 'target declaration not found'
later = [d for d in decl_lines if d[0] > tline[0]]

CH = {'app': ('fn', 'arg'), 'lam': ('type', 'body'), 'forallE': ('type', 'body'), 'letE': ('type', 'value', 'body'),
      'proj': ('struct',), 'mdata': ('expr',)}
BINDS = {('lam', 'body'), ('forallE', 'body'), ('letE', 'body')}

lb = {}
def loose(e):
    if e in lb: return lb[e]
    stack = [(e, False)]
    while stack:
        x, done = stack.pop()
        if x in lb: continue
        k, p = node(x)
        if k == 'bvar': lb[x] = p + 1; continue
        if k not in CH: lb[x] = 0; continue
        if not done:
            stack.append((x, True)); stack.extend((p[f], False) for f in CH[k] if p[f] not in lb); continue
        lb[x] = max([max(0, lb[p[f]] - (1 if (k, f) in BINDS else 0)) for f in CH[k]] + [0])
    return lb[e]

def lookup(c):
    h = h64(c); i = np.searchsorted(hs_sorted, h)
    while i < len(hs_sorted) and hs_sorted[i] == h:
        cand = int(order[i])
        if canon(*node(cand)) == c: return cand
        i += 1
    return None

class Builder:
    def __init__(self): self.new = []; self.nid = NEXT0; self.local = {}
    def mk(self, kind, payload):
        c = canon(kind, payload)
        j = lookup(c)
        if j is not None: return j
        if c in self.local: return self.local[c]
        i = self.nid; self.nid += 1; self.local[c] = i
        self.new.append(json.dumps({'ie': i, kind: payload}, sort_keys=True)); return i

def rebuild(b, path, leaf):
    cur = leaf
    for nid, f in reversed(path):
        k, p = node(nid); q = dict(p); q[f] = cur; cur = b.mk(k, q)
    return cur

# lets inside the target's value (and type), one path each, with binder depth
found = {}
for rf in ('type', 'value'):
    seen = set(); stack = [(tline[3][rf], [], 0)]
    while stack:
        x, path, depth = stack.pop()
        if x in seen: continue
        seen.add(x)
        k, p = node(x)
        if k == 'letE' and x not in found: found[x] = (rf, path, depth)
        if k in CH:
            for f in CH[k]:
                stack.append((p[f], path + [(x, f)], depth + (1 if (k, f) in BINDS else 0)))
say(f'lets in the target: {len(found)}; nodes visited: {len(seen)}')
def show(e, depth=0):
    k, p = node(e)
    if k == 'const': return name_str(p['name'])
    if k == 'app' and depth < 3: return '(' + show(p['fn'], depth + 1) + ' ' + show(p['arg'], depth + 1) + ')'
    if k == 'natVal': return p
    if k == 'bvar': return f'#{p}'
    return k
for L in sorted(found):
    say(f'  let {L}: {name_str(node(L)[1]["name"])} := {show(node(L)[1]["value"])[:120]}  (root {found[L][0]}, depth {found[L][2]})')

def sites(root, pred, maxn):
    out = []; seen = set(); stack = [(root, [], 0)]
    while stack and len(out) < maxn:
        x, path, d = stack.pop()
        if (x, d) in seen: continue
        seen.add((x, d)); k, p = node(x)
        if pred(k, p, d): out.append((path, x, d))
        if k in CH:
            for f in reversed(CH[k]): stack.append((p[f], path + [(x, f)], d + (1 if (k, f) in BINDS else 0)))
    return out

NAT_SUCC = next((i for i in names if name_str(i) == 'Nat.succ'), None)
def is_nat(e):
    k, p = node(e); return k == 'const' and name_str(p['name']) == 'Nat'
def mutants(L):
    rf, path, depth = found[L]; k, p = node(L); out = []
    def add(name, fn):
        b = Builder(); newL = fn(b)
        out.append((name, b, rf, rebuild(b, path, newL) if path else newL))
    # nondep-flip: meaning-preserving control (the official kernel ignores the flag); FLIP_ONLY=1 makes it the only one
    add('nondep-flip', lambda b: b.mk('letE', {**p, 'nondep': not p['nondep']}))
    if os.environ.get('FLIP_ONLY'): return out
    # value-succ: a natural-number let's value v becomes Nat.succ v (same type, different value)
    if NAT_SUCC is not None and is_nat(p['type']):
        add('value-succ', lambda b: b.mk('letE', {**p, 'value': b.mk('app', {'fn': b.mk('const', {'name': NAT_SUCC, 'us': []}), 'arg': p['value']})}))
    for sp, nl, _ in sites(p['value'], lambda k, pp, d: k == 'natVal', 2):
        n = int(node(nl)[1])
        add(f'value-lit {n}->{n+1}', lambda b, sp=sp, n=n: b.mk('letE', {**p, 'value': rebuild(b, sp, b.mk('natVal', str(n + 1)))}))
    for sp, nl, _ in sites(p['body'], lambda k, pp, d: k == 'natVal', 1):
        n = int(node(nl)[1])
        add(f'body-lit {n}->{n+1}', lambda b, sp=sp, n=n: b.mk('letE', {**p, 'body': rebuild(b, sp, b.mk('natVal', str(n + 1)))}))
    if depth > 0:
        for sp, bv, d in sites(p['body'], lambda k, pp, d: k == 'bvar' and pp == d, 2):
            add(f'var-redirect at depth {d}', lambda b, sp=sp, d=d: b.mk('letE', {**p, 'body': rebuild(b, sp, b.mk('bvar', d + 1))}))
    return out

def write(path, b, rf, root):
    q = dict(tline[3]); q[rf] = root
    later_lines = {d[0] for d in later}
    with open(exp, 'rb') as f, open(path, 'wb') as g:
        i = 0
        for raw in f:
            if i != tline[0] and i not in later_lines: g.write(raw)
            i += 1
        for nl in b.new: g.write((nl + '\n').encode())
        g.write((json.dumps({tline[2]: q}, sort_keys=True) + '\n').encode())
        for d in later:
            f.seek(d[1]); g.write(f.readline())

CFG = '''{ "export_file_path": "%s", "use_stdin": false, "stack_size_bytes": 1073741824,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true, "print_success_message": true }'''
def run(cmd, to):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=to); return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return 124, 'timeout'
def patched(f):
    open(f + '.json', 'w').write(CFG % f)
    rc, out = run([NPT, f + '.json'], int(os.environ.get('T_PATCHED', 1800)))
    if rc == 0 and 'no typechecker errors' in out: return 'OK', ''
    if rc in (-9, 137): return 'KILLED', f'rc={rc} (out of memory: killed)'
    return ('TIME' if rc == 124 else 'REJ'), next((l for l in out.splitlines() if 'panicked' in l or 'rror' in l), out[-150:])[:150]
def official(f):
    rc, out = run([LC, '--from-export', f], int(os.environ.get('T_OFFICIAL', 3600)))
    if rc == 0 and 'accepts' in out: return 'OK', ''
    if rc in (-9, 137): return 'KILLED', f'rc={rc} (out of memory: killed)'
    return ('TIME' if rc == 124 else 'REJ'), (out.strip().splitlines() or [f'rc={rc}'])[-1][:150]

if os.environ.get('LIST_ONLY'): sys.exit(0)
lets = sorted(found)
if os.environ.get('LETS'): lets = [int(x) for x in os.environ['LETS'].split(',')]   # explicit let node ids
elif len(lets) > MAXLETS: lets = sorted(random.Random(20261209).sample(lets, MAXLETS))
f = os.path.join(outdir, 'm.ndjson')
rows = []; n_off_rej = 0
# control first: the identity mutant (declaration moved, nothing changed)
if not os.environ.get('SKIP_IDENTITY'):
    b = Builder(); write(f, b, 'value', tline[3]['value'])
    t = time.time(); pv = patched(f); say('identity: patched', pv, f'{time.time()-t:.0f} s')
    t = time.time(); ov = official(f); say('identity: official', ov, f'{time.time()-t:.0f} s')
    rows.append(('-', 'identity', pv[0], ov[0], pv[1], ov[1]))
for L in lets:
    for name, b, rf, root in mutants(L):
        write(f, b, rf, root)
        t = time.time(); pv = patched(f); tp = time.time() - t
        ov = ('-', '')
        if pv[0] == 'OK' or n_off_rej < OFF_REJ:
            if pv[0] != 'OK': n_off_rej += 1
            ov = official(f)
        rows.append((L, name, pv[0], ov[0], pv[1], ov[1]))
        say(f'let {L} {name}: patched {pv[0]} ({tp:.0f} s) official {ov[0]}  {pv[1][:90]}')
with open(os.path.join(outdir, 'results.tsv'), 'w') as g:
    g.write('let\tmutation\tpatched\tofficial\tpatched_msg\tofficial_msg\n')
    for r in rows: g.write('\t'.join(str(x) for x in r) + '\n')
c = collections.Counter((r[1].split()[0], r[2], r[3]) for r in rows)
say('summary (mutation, patched, official): ' + '; '.join(f'{k}: {v}' for k, v in sorted(c.items())))
bad = [r for r in rows if r[2] == 'OK' and r[3] not in ('OK',)]
say(f'patched accepts, official does not: {len(bad)}')
