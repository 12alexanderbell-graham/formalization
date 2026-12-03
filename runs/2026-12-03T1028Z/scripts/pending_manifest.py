#!/usr/bin/env python3
"""List auditor-proposed manifest lines not yet applied (run 2026-12-03T1028Z, annex LIV proposal).

  python3 runs/2026-12-03T1028Z/scripts/pending_manifest.py [repo root]

Why: auditor runs (48.4) may prove bridges but may not edit validation/external_replays.txt, so they write the
replacement lines into runs/<run>/MANIFEST_LINES.txt (runs 2026-12-03T0828Z, 2026-12-03T1028Z). Nothing pointed the
next lock holder at them; run 0828Z applied its own lines by hand after taking the lock. This prints every proposed
line whose extra modules (`Mod=path`) are not all present on the manifest line of the same name, so the lock holder
can apply it (then check_manifest.py, then dispatch external.yml with `only: <line name>`).
Intended home: scripts/external/, called from scripts/start_run.sh after the LOCK section. Exit 0 always.
"""
import glob
import os
import sys


def extras(line):
    f = [x.strip() for x in line.rstrip('\n').split('|')]
    return f[0], (set(f[7].split()) if len(f) > 7 else set())


def main():
    root = sys.argv[1] if len(sys.argv) > 1 else '.'
    manifest = {}
    for line in open(os.path.join(root, 'validation/external_replays.txt'), encoding='utf-8'):
        if line.strip() and not line.startswith('#'):
            name, ex = extras(line)
            manifest[name] = ex
    pending = []
    for p in sorted(glob.glob(os.path.join(root, 'runs/*/MANIFEST_LINES.txt'))):
        for line in open(p, encoding='utf-8'):
            if not line.strip() or line.startswith('#'):
                continue
            name, ex = extras(line)
            missing = ex - manifest.get(name, set())
            if name not in manifest or missing:
                pending.append((os.path.relpath(p, root), name, sorted(missing)))
    if not pending:
        print('pending manifest lines: none')
    for p, name, missing in pending:
        print(f'PENDING {name} (from {p}): manifest lacks {" ".join(missing) or "the whole line"}')


if __name__ == '__main__':
    main()
