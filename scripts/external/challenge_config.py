#!/usr/bin/env python3
"""Resolve a manifest line's `@json` fields from the outside challenge's own comparator config (run 2026-12-20T0227Z).

  python3 scripts/external/challenge_config.py <outside lean root> <challenge module> <X_SOL field> <X_THMS field>

Prints `X_SOL=...` and `X_THMS=...` lines for $GITHUB_ENV (the resolved values), and the same to stderr for the log.
A field that is not `@json` is passed through unchanged.

Why (annex LIV): OpenAI's release moved to 25d68c071 on 2026-12-19 with five new comparator challenges (BSD,
FunctionFieldBSD, ShaAV, ShaFiniteness, TateDivisorsSurface). Until 2026-12-16 a run read each new challenge's
`ComparatorChallenges/<Name>.json` in a local clone to write the manifest line (solution module, theorem names).
Since run 2026-12-18T1227Z runs do not read outside file contents from the session (STATE open question 1; the
session's GitHub scope is this repository only), so a new family of an outside release could not get a replay
line at all: the external test stopped at the release watch. The replay job already checks out the outside project
at the pinned revision and reads its lakefile, toolchain, manifest and sources; this step lets it read the
challenge's own config too, so a line can be written as
  O-x | <url> | <rev> | lean | @json | ComparatorChallenges.X | @json | <extras>
and the replay log ("resolved from ComparatorChallenges/X.json: ...") gives the names for the pinned line that
replaces it. Fails loudly (exit 1) on a missing config, a missing key, or a name that is not a Lean identifier, so a
bad config can never produce an empty theorem list (which would make the comparison vacuous).
"""
import json
import os
import re
import sys

IDENT = re.compile(r"^[A-Za-z_\u00c0-\uffff][A-Za-z0-9_'!?.\u00c0-\uffff«»]*$")


def main():
    root, chal, sol, thms = sys.argv[1:5]
    if sol != '@json' and thms != '@json':
        print(f'X_SOL={sol}')
        print(f'X_THMS={thms}')
        return
    path = os.path.join(root, *chal.split('.')) + '.json'
    if not os.path.isfile(path):
        sys.exit(f'challenge_config: no comparator config {path} for {chal}')
    cfg = json.load(open(path, encoding='utf-8'))
    for k in ('solution_module', 'theorem_names'):
        if k not in cfg:
            sys.exit(f'challenge_config: {path} has no key {k} (keys: {sorted(cfg)})')
    rsol = cfg['solution_module']
    rthms = cfg['theorem_names']
    if isinstance(rthms, str):
        rthms = rthms.split()
    if not isinstance(rsol, str) or not IDENT.match(rsol):
        sys.exit(f'challenge_config: solution_module {rsol!r} is not a module name')
    if not rthms or not all(isinstance(t, str) and IDENT.match(t) for t in rthms):
        sys.exit(f'challenge_config: theorem_names {rthms!r} is empty or not a list of names')
    out_sol = rsol if sol == '@json' else sol
    out_thms = ' '.join(rthms) if thms == '@json' else thms
    rel = os.path.relpath(path, root)
    print(f'resolved from {rel}: solution module {rsol}; theorems {" ".join(rthms)} (config keys: {sorted(cfg)})',
          file=sys.stderr)
    if sol != '@json' and sol != rsol:
        print(f'NOTE: the line names solution module {sol}; the config says {rsol}', file=sys.stderr)
    print(f'X_SOL={out_sol}')
    print(f'X_THMS={out_thms}')


if __name__ == '__main__':
    main()
