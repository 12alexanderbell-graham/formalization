#!/usr/bin/env python3
"""Import closure of a module inside an outside Lean project (its own files only) and a static scan for
constructs that can make a kernel-checked proof mean less than it says (run 2026-12-10T1428Z, auditor).
Usage: closure_scan.py <lean root> <Module.Name> [...]"""
import re, sys, pathlib, collections
root = pathlib.Path(sys.argv[1]); mods = sys.argv[2:]
imp = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
def path(m): return root / (m.replace('.', '/') + '.lean')
seen, todo = set(), list(mods)
while todo:
    m = todo.pop()
    if m in seen or not path(m).exists(): continue
    seen.add(m)
    for d in imp.findall(path(m).read_text(encoding='utf-8')): todo.append(d)
pats = {
 'axiom': r'^\s*(?:private\s+|protected\s+)?axiom\s', 'sorry': r'\bsorry\b', 'admit': r'\badmit\b',
 'native_decide': r'native_decide|decide\s*\+native|Lean\.ofReduceBool|ofReduceNat',
 'implemented_by/extern': r'@\[[^\]]*(implemented_by|extern)', 'csimp': r'@\[[^\]]*csimp',
 'unsafe': r'\bunsafe\b', 'opaque': r'^\s*(?:private\s+|protected\s+)?opaque\s', 'partial': r'\bpartial\s+def\b',
 'debug/skipKernel': r'debug\.skipKernelTC|skipKernel|Kernel\.Environment|addDeclWithoutChecking|unsafeCast',
 'macro/elab/syntax': r'^\s*(?:local\s+|scoped\s+)?(?:macro|elab|syntax|macro_rules|elab_rules)\b',
 'run_cmd/initialize': r'\b(run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b',
 'set_option maxRecDepth/others': r'set_option\s+(?!maxHeartbeats|maxRecDepth|linter|autoImplicit|synthInstance)[\w.]+',
 'class (hypothesis-carrying)': r'^\s*class\s',
}
hits = collections.defaultdict(list)
lines = 0
for m in sorted(seen):
    t = path(m).read_text(encoding='utf-8'); lines += t.count('\n')
    # strip comments roughly for sorry/admit detection
    tc = re.sub(r'/-.*?-/', '', t, flags=re.S); tc = re.sub(r'--[^\n]*', '', tc)
    for k, p in pats.items():
        for mm in re.finditer(p, tc, re.M):
            ln = tc[:mm.start()].count('\n') + 1
            hits[k].append(f'{m}:{ln}: ' + tc.splitlines()[ln-1].strip()[:140])
print(f'closure: {len(seen)} project modules, {lines} lines')
for k in pats:
    print(f'== {k}: {len(hits[k])}')
    for h in hits[k][:40]: print('  ' + h)
