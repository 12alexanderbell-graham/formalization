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
import re
import sys

PAT = re.compile(r'Mathlib lacks|not in Mathlib|absent from Mathlib|Mathlib has no|missing from Mathlib|'
                 r'lacks from Mathlib|absent in Mathlib')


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


if __name__ == '__main__':
    main()
