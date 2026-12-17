#!/usr/bin/env python3
"""Target-O rows still NOT DONE whose blocker line in validation/EXTERNAL_BLOCKERS.md says FIXED (re-try queue).

  python3 scripts/external/fixed_blockers.py

Why (run 2026-12-17T2027Z, annex LIV): O51's blocker ("composition of polynomial-time TM2 machines, absent from
Mathlib") was fixed on 2026-12-04 with general tools and its line says "Remaining for O51: its readers' concrete
translators"; the row kept saying "absent from Mathlib" and no run returned to it for 13 days. Run 1627Z found the
same with O83 (a blocker filed before `pin_env.sh` existed, closed in 40 lines once tried). A fixed blocker is work
waiting, not a verdict: print each such row with the blocker's status cell so the lock holder can pick it up.
"""
import re

rows = {}
for line in open('validation/EXTERNAL_O.md', encoding='utf-8'):
    m = re.match(r'\| (O\d+) ', line)
    if m:
        cols = line.split('|')
        rows[m.group(1)] = cols[3].strip() if len(cols) > 3 else ''
n = 0
for line in open('validation/EXTERNAL_BLOCKERS.md', encoding='utf-8'):
    if not line.startswith('|'):
        continue
    cols = [c.strip() for c in line.split('|')]
    if len(cols) < 3 or not re.search(r'\bFIXED\b', line):
        continue
    status = cols[-2] if cols[-1] == '' else cols[-1]
    for oid in sorted(set(re.findall(r'\bO\d+\b', cols[1])), key=lambda x: int(x[1:])):
        v = rows.get(oid, '')
        if v.startswith('**NOT DONE'):
            n += 1
            print(f'{oid}: row NOT DONE; blocker says FIXED: {status[:220]}')
print(f'# {n} NOT DONE rows with a FIXED blocker (re-try them)')
