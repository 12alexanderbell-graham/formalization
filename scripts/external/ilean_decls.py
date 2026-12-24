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

Run 2026-12-24T0827Z (annex LIV): a hit whose name starts with `_private.` is PRIVATE to its module (Lean's module
system: a `module` file's declarations are private unless `public`), so no closure can use it, and the value of a
`public def` is hidden unless its file says `@[expose]`. Run 0627Z's route planned the Galois equivariance of OpenAI's
`Kummer.rational` "as in `Kummer.integral_pull`", whose proof uses the private `char`, `char_eval`, `equiv`; the step
could only be done by rebuilding the map from the public pieces (`runs/2026-12-24T0827Z/O/ffbsd/equiv/KummerSemi.lean`).
Such hits are now printed as `PRIVATE <short name>`, and `--public` drops them. Before planning a route through a
lemma's PROOF, check that every name the proof uses is public here; a `public def` without `@[expose]` in its file can
be used but not unfolded.
"""
import json, os, re, sys


def selftest():
    import tempfile
    d = tempfile.mkdtemp()
    os.makedirs(os.path.join(d, 'lib', 'lean', 'M'))
    json.dump({'decls': {'_private.M.X.0.N.char': [3, 0], 'N.integral': [5, 0]}},
              open(os.path.join(d, 'lib', 'lean', 'M', 'X.ilean'), 'w'))
    import io, contextlib
    for flags, want in (([], ['N.integral  M.X:6', 'PRIVATE N.char  M.X:4']), (['--public'], ['N.integral  M.X:6'])):
        out = io.StringIO()
        sys.argv = ['x', d, 'N\\.'] + flags
        with contextlib.redirect_stdout(out):
            main()
        got = sorted(out.getvalue().split('\n')[:-1])
        assert got == sorted(want), (flags, got)
    print('ilean_decls selftest: OK')
    return 0


def main():
    a = [x for x in sys.argv[1:] if x not in ('--all', '--public')]
    show_all = '--all' in sys.argv[1:]
    public_only = '--public' in sys.argv[1:]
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
                    if name.startswith('_private.'):
                        if public_only:
                            continue
                        name = 'PRIVATE ' + name.split('.0.', 1)[-1]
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
    sys.exit(selftest() if sys.argv[1:] == ['--selftest'] else main())
