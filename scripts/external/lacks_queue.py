#!/usr/bin/env python3
"""Rows of validation/EXTERNAL_O.md that rest on "Mathlib lacks X": a re-examination queue, not a verdict.

  python3 scripts/external/lacks_queue.py [validation/EXTERNAL_O.md]

Prints, per target-O row whose verdict is NOT DONE, each clause that says a theorem is absent from Mathlib ("Mathlib lacks", "not in
Mathlib", "absent from Mathlib", "Mathlib has no", "missing from Mathlib"), with ~160 characters of context.

Why (run 2026-12-17T0227Z, annex LIV): three links filed as blocked because "Mathlib lacks" a theorem were closed
in under an hour each once someone looked: O123 `SameCone` (Gårding convexity; an elementary eigenvalue route,
run 2026-12-17T0027Z), O52 non-linearity (Malcev's theorem: 150 lines from Zariski's lemma and Jacobson rings,
both in Mathlib, plus `IsJacobsonRing ℤ`, 20 lines) and O127 power cancellation (the Gauss-sum cube identity:
OpenAI's own library proves it, `gaussAtPrime_cube`; the adjudicator could not look because the run's sparse
clone held only ComparatorChallenges/ and docs/). "Mathlib lacks X" says where X is not; it does not say X is
long or that the outside library lacks it. For each queued clause: run release_search.py on the outside library
at the pin (with the library checked out, not only the challenges), estimate X's length from a written proof
sketch, and either close it or record both results next to the clause.
"""
import glob
import os
import re
import sys

PAT = re.compile(r'Mathlib lacks|not in Mathlib|absent from Mathlib|Mathlib has no|missing from Mathlib|'
                 r'lacks from Mathlib|absent in Mathlib|Mathlib has neither|nothing in Mathlib')


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else 'validation/EXTERNAL_O.md'
    rows = 0
    for line in open(path, encoding='utf-8'):
        m = re.match(r'\| (O\d+) ', line)
        if not m:
            continue
        # Run 2026-12-17T2027Z (annex LIV): of 23 rows listed, about half were DONE rows whose older text still says
        # "not in Mathlib" about a gap later closed (O123, O133, O126, O174...). Queue only rows whose verdict is NOT DONE.
        cols = line.split('|')
        if len(cols) > 3 and not cols[3].strip().startswith('**NOT DONE'):
            continue
        hits = list(PAT.finditer(line))
        if not hits:
            continue
        rows += 1
        for x in hits:
            s = max(0, x.start() - 160)
            print(f'{m.group(1)}: …{line[s:x.end() + 60].strip()}…')
    print(f'# {rows} rows rest on a "Mathlib lacks" clause (re-examine: release_search.py + length estimate)')
    # Run 2026-12-18T0627Z (annex LIV): O125 reader B's Corollary 1.2 was classed "UNDISCLOSED, not CLOSABLE" by the
    # 2026-12-12 adjudication because existence for the weak Dirichlet problem "is not in Mathlib"; the row in
    # EXTERNAL_O.md said only "UNDISCLOSED", so this queue never listed it for six days. It took 800 lines in about
    # 25 minutes (Lax-Milgram is in Mathlib; Poincare is 60 lines). The reason sat in the adjudication file, not in the
    # row. Also scan the adjudication files of rows that are still NOT DONE.
    notdone = set()
    for line in open(path, encoding='utf-8'):
        m = re.match(r'\| (O\d+) ', line)
        if m and len(line.split('|')) > 3 and line.split('|')[3].strip().startswith('**NOT DONE'):
            notdone.add(m.group(1))
    root = os.path.dirname(os.path.dirname(os.path.abspath(path)))
    adj = 0
    for f in sorted(glob.glob(os.path.join(root, 'runs', '*', 'adjudication', 'O*.md'))):
        fam = os.path.basename(f)[:-3]
        if fam not in notdone:
            continue
        hits = [ln for ln in open(f, encoding='utf-8') if PAT.search(ln)]
        if not hits:
            continue
        adj += 1
        for ln in hits:
            x = PAT.search(ln)
            s0 = max(0, x.start() - 160)
            print(f'{fam} ({os.path.relpath(f, root)}): …{ln[s0:x.end() + 60].strip()}…')
    print(f'# {adj} adjudication files of NOT DONE rows rest on a "Mathlib lacks" clause (a reading conditional on its own '
          f'hypotheses needs no frozen statement: try to prove it outright)')

    # Run 2026-12-19T0427Z (annex LIV): O130's two open links rested on "not in Mathlib" clauses written in the
    # docstrings of the closure MODULE (`BridgeA_Boundary`: "Bridson-Haefliger III.H.3 ... Mathlib has neither";
    # the torsion-free corollaries: "Mathlib has `IsCoveringMap` but not the deck-group/pi_1 identification"). Both
    # closed in one run from OpenAI's library and Mathlib at the pin (`IsQuotientCoveringMap.fundamentalGroupEquiv`).
    # Also scan the .lean modules of every manifest line named in a NOT DONE row.
    lines = {}
    mpath = os.path.join(root, 'validation', 'external_replays.txt')
    if os.path.exists(mpath):
        for ln in open(mpath, encoding='utf-8'):
            parts = [x.strip() for x in ln.split('|')]
            if len(parts) >= 8 and not ln.startswith('#'):
                lines[parts[0]] = [kv.split('=', 1)[1] for kv in parts[7].split() if '=' in kv]
    rowtext = {}
    for line in open(path, encoding='utf-8'):
        m = re.match(r'\| (O\d+) ', line)
        if m and m.group(1) in notdone:
            rowtext[m.group(1)] = line
    # Run 2026-12-19T0627Z (annex LIV): O122's five listed clauses ("Mathlib has no lemma saying that a tree in which
    # every vertex has exactly d neighbours ...") sit in modules that PROVE the lemma (`TreeCore.lean`, since
    # 2026-12-03; recorded in EXTERNAL_O.md as "Bridges proved"); a run reading the queue had to rediscover that.
    # Tag a module whose path appears in a record line that says it proved or fixed something.
    recs = []
    for rp in (path, os.path.join(root, 'validation', 'EXTERNAL_BLOCKERS.md')):
        if os.path.exists(rp):
            sect = ''
            for ln in open(rp, encoding='utf-8'):
                if ln.startswith('#'):
                    sect = ln
                # a line under a "## Bridges proved ..." header counts as a record of proof
                recs.append(('PROVED ' if re.search(r'[Pp]roved|PROVED', sect) else '') + ln)

    def proved_here(rel):
        key = rel
        return any(re.search(re.escape(key) + r'[^|;]{0,60}?\b(proves|PROVED|FIXED)\b', ln) or
                   re.search(r'\b(PROVED|FIXED|[Bb]ridges proved)\b[^|;]{0,40}?' + re.escape(key), ln) for ln in recs)

    mods = 0
    seen = set()
    for name, files in sorted(lines.items()):
        fams = [f for f, t in rowtext.items() if re.search(re.escape(name) + r'(?![\w-])', t)]
        if not fams:
            continue
        for rel in files:
            if rel in seen or not rel.endswith('.lean') or 'Readings' in os.path.basename(rel):
                continue
            seen.add(rel)
            fp = os.path.join(root, rel)
            if not os.path.exists(fp):
                continue
            hits = [ln for ln in open(fp, encoding='utf-8') if PAT.search(ln)]
            if not hits:
                continue
            mods += 1
            tag = ' [RECORDED AS PROVED in this module: check the record before working it]' if proved_here(rel) else ''
            for ln in hits:
                x = PAT.search(ln)
                s0 = max(0, x.start() - 120)
                print(f'{",".join(sorted(fams))} ({rel}){tag}: …{ln[s0:x.end() + 60].strip()}…')
    print(f'# {mods} closure modules of NOT DONE rows carry a "Mathlib lacks" clause in their text (check the pin\'s Mathlib '
          f'and the outside library: grep the pin, lib_probe.sh -t)')


if __name__ == '__main__':
    main()
