#!/usr/bin/env python3
"""Rows of validation/EXTERNAL_O.md that rest on "the reading does not follow from the frozen statement": a re-try queue.

  python3 scripts/external/underived_queue.py [validation/EXTERNAL_O.md]

Prints, per target-O row whose verdict is NOT DONE, each clause saying that a reading or claim is not derivable from
the frozen statement ("not derivable", "does not follow", "not a consequence", "cannot be derived", "no frozen
counterpart"), with ~160 characters of context, and whether the clause names a Lean refutation file.

Why (run 2026-12-18T0027Z, annex LIV): two runs (2026-11-27T0628Z, 2026-12-17T2227Z) filed O27 reader B's Hilbert
reading (closed balls, constant exactly 76800) as "not a consequence of the frozen open-ball statement"; both kept
OpenAI's witness set fixed. The frozen theorem is existential in the set, and the closure of OpenAI's set is
closed-ball doubling with the same constant in the complete space ℓ₂: 230 lines
(`runs/2026-12-18T0027Z/O/doubling/ClosureB2.lean`, general tool `closure_closedDoubling`). For a TRUE reading,
"does not follow from the frozen statement" is never a Lean fact (a true statement follows from anything); what the
clause can honestly say is "derivation not found", with what was tried. Before filing such a clause, or when this
queue lists one: (1) if the frozen statement is existential in an object (a set, metric, constant, machine,
encoding), try transforming the witness (closure, completion, restriction, rescaling, a power of the constant,
pullback by a diffeomorphism, a padded machine); (2) if the reading may be FALSE, try to refute it in Lean (that IS
a Lean fact, and a different finding); (3) otherwise record what was tried and an estimate next to the clause.
A clause that already cites a refutation (`gap_`, `refut`, `counterexample`, `false`) is marked [refuted?] for the
reader to confirm, not dropped.
"""
import re
import sys

PAT = re.compile(r'not derivable|does not follow|not a consequence|cannot be derived|can not be derived|'
                 r'no frozen counterpart|not follow from the frozen', re.I)
REF = re.compile(r'gap_|refut|counterexample|counter-model|proved false|is false', re.I)


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else 'validation/EXTERNAL_O.md'
    rows = 0
    for line in open(path, encoding='utf-8'):
        m = re.match(r'\| (O\d+) ', line)
        if not m:
            continue
        cols = line.split('|')
        if len(cols) > 3 and not cols[3].strip().startswith('**NOT DONE'):
            continue
        hits = list(PAT.finditer(line))
        if not hits:
            continue
        rows += 1
        for x in hits:
            s = max(0, x.start() - 160)
            ctx = line[s:x.end() + 100]
            tag = ' [refuted?]' if REF.search(ctx) else ''
            print(f'{m.group(1)}{tag}: …{ctx.strip()}…')
    print(f'# {rows} NOT DONE rows rest on a "does not follow from the frozen statement" clause '
          f'(re-try: transform the witness, or refute in Lean)')


if __name__ == '__main__':
    main()
