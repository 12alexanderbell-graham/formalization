#!/usr/bin/env python3
"""Per DONE family of target O (validation/EXTERNAL_O.md): reading theorems that coverage.py counts closed
on some manifest line of the family but that no manifest line of the family closes under coverage_strict's rule.
Usage: python3 done_coverage.py <repo root>"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import coverage_strict as cs
root = sys.argv[1]
lines = {}
for line in open(os.path.join(root, 'validation/external_replays.txt'), encoding='utf-8'):
    if line.startswith('#') or '|' not in line: continue
    cells = [c.strip() for c in line.split('|')]
    lines.setdefault(cells[0], []).append(cells[-1].split())
for line in open(os.path.join(root, 'validation/EXTERNAL_O.md'), encoding='utf-8'):
    if not line.startswith('| O'): continue
    c = line.split('|')
    if len(c) < 4 or not c[3].strip().startswith('**DONE'): continue
    fid = c[1].strip()
    names = [n for n in dict.fromkeys(re.findall(r'\bO-[A-Za-z0-9-]+', line)) if n in lines]
    status = {}  # (reading file, theorem) -> [old_hit_any, new_hit_any, kinds]
    for n in names:
        for extra in lines[n]:
            reads = [e.split('=', 1)[1] for e in extra if e.startswith('Readings.')]
            clos = [os.path.join(root, e.split('=', 1)[1]) for e in extra if e.startswith('Closure.')]
            clos = [x for x in clos if os.path.exists(x)]
            for r in reads:
                rp = os.path.join(root, r)
                if not os.path.exists(rp): continue
                for t, o, nw, ents in cs.judge(rp, clos):
                    s = status.setdefault((r, t), [False, False, set(), set()])
                    s[0] |= o; s[1] |= nw; s[2] |= {e[0] for e in ents}
                    s[3] |= {e[2][:120] for e in ents if e[0] == 'CONDITIONAL'}
    bad = [(k, v) for k, v in status.items() if v[0] and not v[1]]
    unc = [k for k, v in status.items() if not v[0]]
    print(f"{fid}\tlines={len(names)}\treadings={len(status)}\tstrict-open-but-old-closed={len(bad)}\told-uncovered={len(unc)}")
    for (r, t), v in bad:
        print(f"    {t}\t{','.join(sorted(v[2]))}\t{' | '.join(sorted(v[3]))[:200]}")
