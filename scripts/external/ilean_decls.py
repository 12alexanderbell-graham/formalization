#!/usr/bin/env python3
"""Search every declaration of an outside build by name, with its module and source line, from the .ilean files
(run 2026-12-24T0227Z, annex LIV).

  python3 scripts/external/ilean_decls.py <fetch_build.sh dir> <regex> [<regex> ...]
  e.g. python3 scripts/external/ilean_decls.py /home/claude/ext/art/td 'Site\\.Gen\\.act' 'act_(good|map|global)'

Every regex must match the full declaration name (Python `re.search`, case-sensitive). Prints `name  Module:line`,
sorted by name, at most 400 lines (`--all` for every match).

Why: run 2026-12-24T0227Z needed OpenAI's API for generizations on its étale site (`Site.Gen.act_good`, `act_map`,
`push_act`, `IsIso.act_bijective`, `liftLocEquiv`, `ofField_comp`); the sources of that part were not checked out and
`lib_names.sh` loads the whole build into Lean (it times out at 900 s on 3,000-module builds, PROMPT_NOTES). The
`.ilean` file of each module lists its declarations under `decls` with source positions; reading all 3,612 of them takes
about a second, and each hit names the module and line to read or `#check`.
"""
import json, os, re, sys


def main():
    a = [x for x in sys.argv[1:] if x != '--all']
    show_all = '--all' in sys.argv[1:]
    if len(a) < 2:
        print(__doc__)
        return 2
    art, pats = a[0], [re.compile(p) for p in a[1:]]
    root = os.path.join(art, 'lib', 'lean')
    hits = []
    for dp, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith('.ilean'):
                continue
            path = os.path.join(dp, f)
            mod = os.path.relpath(path, root)[:-len('.ilean')].replace(os.sep, '.')
            try:
                d = json.load(open(path))
            except (OSError, ValueError):
                continue
            for name, pos in (d.get('decls') or {}).items():
                if all(p.search(name) for p in pats):
                    line = pos[0] + 1 if isinstance(pos, list) and pos else '?'
                    hits.append((name, mod, line))
    hits.sort()
    for name, mod, line in hits if show_all else hits[:400]:
        print(f'{name}  {mod}:{line}')
    if not show_all and len(hits) > 400:
        print(f'# {len(hits)} matches, first 400 shown (--all for every match)')
    if not hits:
        print('# no declaration matches every pattern')
    return 0


if __name__ == '__main__':
    sys.exit(main())
