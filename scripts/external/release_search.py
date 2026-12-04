#!/usr/bin/env python3
"""Search a whole outside Lean release for declarations before recording that a result is ABSENT from it.

  python3 scripts/external/release_search.py <outside lean dir> <regex> [<regex> ...] [--kinds theorem,def,...]

Prints every `theorem` / `lemma` / `def` / `structure` / `abbrev` / `inductive` / `class` / `instance` declaration
whose NAME or SIGNATURE LINE matches any regex (case-insensitive), grouped by family directory (the first two
path components under the outside lean dir, e.g. `OAI/Computability/BinPacking`), with file:line. The frozen
challenge files (ComparatorChallenges/) are searched too and listed separately.

Why (run 2026-12-04T0828Z, annex LIV): runs 2026-12-04T0428Z and 0628Z recorded "Cook-Levin: no SAT/3SAT
hardness in the release" after reading the k-median and Unique Games libraries only (the families under audit),
and two blocker lines and a run record said the link was absent from the release. OpenAI's bin-packing library
proves it (`BinPackingGames.Foundations.Complexity.CookLevin.Completeness.threeSATReduction`: every language with
a polynomial-time TM2 verifier reduces in polynomial time to 3SAT), and the perfect-completeness library proves
a second copy. A whole-release search for `threeSAT|CookLevin|InNP` finds both in one second. Rule: a blocker or
record that says a result is absent from an outside release cites this script's output for the search terms.
"""
import os
import re
import sys
from collections import defaultdict

KINDS_DEFAULT = ['theorem', 'lemma', 'def', 'structure', 'abbrev', 'inductive', 'class', 'instance']


def main():
    args = sys.argv[1:]
    kinds = KINDS_DEFAULT
    if '--kinds' in args:
        i = args.index('--kinds')
        kinds = args[i + 1].split(',')
        args = args[:i] + args[i + 2:]
    if len(args) < 2:
        print(__doc__)
        sys.exit(2)
    root, pats = args[0], [re.compile(p, re.I) for p in args[1:]]
    decl = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*('
                      + '|'.join(kinds) + r')\s+(\S+)(.*)$')
    hits = defaultdict(list)
    nfiles = 0
    for dp, _, fs in os.walk(root):
        if '/.lake' in dp or '/.git' in dp:
            continue
        for f in fs:
            if not f.endswith('.lean'):
                continue
            nfiles += 1
            p = os.path.join(dp, f)
            rel = os.path.relpath(p, root)
            parts = rel.split(os.sep)
            fam = parts[0] if parts[0] == 'ComparatorChallenges' else os.sep.join(parts[:3])
            try:
                lines = open(p, encoding='utf-8', errors='replace').read().splitlines()
            except OSError:
                continue
            for n, ln in enumerate(lines, 1):
                m = decl.match(ln)
                if m and any(q.search(m.group(2)) or q.search(m.group(3)) for q in pats):
                    hits[fam].append(f'{rel}:{n}: {m.group(1)} {m.group(2)}{m.group(3)[:100]}')
    total = sum(len(v) for v in hits.values())
    print(f'release_search: {nfiles} .lean files under {root}; {total} matching declarations in {len(hits)} '
          f'families for {" | ".join(a for a in args[1:])}')
    for fam in sorted(hits, key=lambda k: (k == 'ComparatorChallenges', k)):
        print(f'== {fam} ({len(hits[fam])})')
        for h in hits[fam][:25]:
            print('  ' + h)
        if len(hits[fam]) > 25:
            print(f'  ... {len(hits[fam]) - 25} more')


if __name__ == '__main__':
    main()
