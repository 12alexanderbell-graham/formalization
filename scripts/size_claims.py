#!/usr/bin/env python3
"""List every open item that is sized as long work ("several runs", "large", ...) in STATE's exact next step and in
the OPEN lines of validation/EXTERNAL_BLOCKERS.md (run 2026-12-20T1627Z, annex LIV).

  python3 scripts/size_claims.py

Why: size estimates written before the pieces are listed have been wrong by an order of magnitude, always in the
same direction, and an item sized "several runs" is left for later:
  - O113 K_D non-vacuity, "several runs" (run 2026-12-19T2227Z): 45 minutes (run 2026-12-20T0027Z);
  - O140 reader C uniqueness, "large, needs the trace theorem" (2026-12-12): 35 minutes (run 2026-12-19T2227Z);
  - O140 reader C refutations, "several hundred lines over more than one run": 25 minutes (run 2026-12-19T2027Z);
  - O176 weak Mordell-Weil over Q, "several runs" (run 2026-12-20T1427Z): about 70 minutes including the Mathlib TODO
    finiteness of K(S,n) (run 2026-12-20T1627Z).
Each time the work was short because Mathlib at the pin already had the hard inputs (class number, Dirichlet units,
fractional-ideal counts, Mathlib's addition polynomial), which nobody had listed when the estimate was written.
Rule (PROMPT working note of run 1627Z): an item may be sized as long work only next to a piece list in plain words,
each piece with its `mathlib_concept.py` hit or the named gap; this script prints the items that need one.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAT = re.compile(r"several runs|many runs|multi-run|\blarge\b|several hundred lines|more than one run", re.I)


def state_items():
    t = open(os.path.join(ROOT, "STATE.md"), encoding="utf-8").read()
    i = t.find("## Exact next step")
    if i < 0:
        return []
    out = []
    for line in t[i:].splitlines()[1:]:
        if line.startswith("## "):
            break
        if PAT.search(line):
            out.append(("STATE", line.strip()))
    return out


def blocker_items():
    p = os.path.join(ROOT, "validation", "EXTERNAL_BLOCKERS.md")
    out = []
    for line in open(p, encoding="utf-8"):
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not cells or "OPEN" not in cells[-1] or "FIXED" in cells[-1]:
            continue
        if PAT.search(line):
            out.append(("BLOCKERS", cells[0][:80] + " | " + cells[1][:80]))
    return out


items = state_items() + blocker_items()
print(f"# {len(items)} open items sized as long work: list their pieces (mathlib_concept.py per piece) before deferring")
for src, s in items:
    m = PAT.search(s)
    print(f"{src}: ...{s[max(0, m.start() - 160):m.end() + 40]}..." if src == "STATE" else f"{src}: {s}")
sys.exit(0)
