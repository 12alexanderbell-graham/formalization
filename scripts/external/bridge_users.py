#!/usr/bin/env python3
"""Which modules of an outside build USE a given Mathlib constant (run 2026-12-23T1227Z, annex LIV).

    python3 scripts/external/bridge_users.py <fetch_build.sh dest> <substring> [<substring> ...] [--prefix OAI]

For every `.ilean` of the outside project (module names starting with --prefix, default `OAI`), prints each Mathlib
(or other non-project) constant whose full name contains one of the substrings, with the project modules that
reference it, most-used first. Reading the `.ilean` JSON only: no Lean, a few seconds.

Why: a blind reader states an outside claim in Mathlib's vocabulary (`Sheaf.H`, `Ext`, `groupCohomology`, ...); the
outside library states it in its own. The place where the library meets Mathlib's vocabulary is the bridge a closure
needs, and it need not sit in the family's directory. Runs 2026-12-23T0827Z and 1227Z filed the O176 closures as
needing "a comparison of étale cohomology with the readers' objects" and searched `FunctionFieldBSD/EtaleCohomology`,
`KummerCohomology`, `TateShafarevich` by OpenAI's names; the comparison (`EtID.toH : AbSh.H A n ≃+ Sheaf.H (E A) n`,
standard axioms) sits in `OAI.NumberTheory.Transcendence.Et.CohomologyComparison`, found by asking which modules
reference Mathlib's `CategoryTheory.Sheaf.H`. Use this before writing "the library has no bridge to X".
"""
import collections
import glob
import json
import os
import sys


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    prefix = 'OAI'
    if '--prefix' in argv:
        i = argv.index('--prefix')
        prefix = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    art, subs = argv[0], argv[1:]
    root = os.path.join(art, 'lib', 'lean')
    files = glob.glob(os.path.join(root, prefix, '**', '*.ilean'), recursive=True)
    if not files:
        print(f'no .ilean files under {root}/{prefix} (run fetch_build.sh first)', file=sys.stderr)
        return 1
    users = collections.defaultdict(set)
    for f in files:
        try:
            d = json.load(open(f, encoding='utf-8'))
        except (OSError, ValueError) as e:
            print(f'unreadable {f}: {e}', file=sys.stderr)
            continue
        mod = d.get('module', os.path.relpath(f, root))
        for k in d.get('references', {}):
            try:
                j = json.loads(k)
            except ValueError:
                continue
            c = j.get('c')
            if not c or c.get('m', '').startswith(prefix + '.'):
                continue
            n = c.get('n', '')
            if any(s in n for s in subs):
                users[n].add(mod)
    for n in sorted(users, key=lambda x: (-len(users[x]), x)):
        mods = sorted(users[n])
        print(f'{n}  ({len(mods)} modules): ' + ', '.join(mods[:6]) + (' ...' if len(mods) > 6 else ''))
    print(f'# {len(users)} constants matching {subs} referenced by {prefix} modules ({len(files)} .ilean files)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
