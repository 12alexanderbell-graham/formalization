#!/usr/bin/env python3
"""List what one module of an outside build defines and references, from its .ilean (run 2026-12-20T1227Z, annex LIV).

  python3 scripts/external/ilean_refs.py <fetch_build.sh dir> <Module> [--defs] [--grep WORD]
  e.g. python3 scripts/external/ilean_refs.py /home/claude/ext/art/bsd OAI.NumberTheory.BSD.WeakBSD

Why: run 2026-12-20T1027Z tried to search OpenAI's BSD library by importing the 14,695-module closure of the
solution, which had not loaded after 30 minutes on 2 cores; O176's BSD closures stayed filed under "Hasse's bound and
modularity are missing". Every build artifact carries `.ilean` files (JSON): `references` holds each constant a module
mentions, with its defining module, and marks the ones it defines. The solution module's list named
`OAI.NumberTheory.BSD.RADCOM.main : MainStatement` at once; its statement was then printed in about 30 s with
`scripts/external/read_olean.sh`, and readers A and B closed from it the same run.
"""
import json, os, sys

def main():
    a = sys.argv[1:]
    if len(a) < 2:
        print(__doc__); return 2
    art, mod = a[0], a[1]
    defs_only = '--defs' in a
    word = a[a.index('--grep') + 1] if '--grep' in a else None
    path = os.path.join(art, 'lib', 'lean', *mod.split('.')) + '.ilean'
    d = json.load(open(path))
    print(f'# {mod}: direct imports ' + ' '.join(x[0] for x in d.get('directImports', [])))
    for k, v in d['references'].items():
        j = json.loads(k)
        if 'c' not in j:
            continue
        n, m = j['c']['n'], j['c']['m']
        isdef = bool(isinstance(v, dict) and v.get('definition'))
        if defs_only and not isdef:
            continue
        if word and word.lower() not in n.lower():
            continue
        print(('DEF ' if isdef else 'REF ') + n + '  @' + m)
    return 0

if __name__ == '__main__':
    sys.exit(main())
