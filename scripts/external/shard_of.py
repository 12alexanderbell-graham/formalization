#!/usr/bin/env python3
"""Which leanchecker shard holds a module, for any shard count (run 2026-12-19T1227Z, annex LIV).

    python3 scripts/external/shard_of.py <fetch_build dir> <manifest line> <n shards> <module> [<module> ...]

Why: a heavy module whose one-at-a-time retry was cut off by the step limit (O-qrh-hecke shard 1 of 50469321226:
`Detector` had 36 of its 90 minutes, `WholePriorityRays` was never reached) needs a re-run of a SMALL shard holding
it, with a long second attempt (external.yml lc_from_run + lc_shards + lc_only_shards + lc_retry_minutes). The shard
of a module is fixed by replay.sh's shard mode: ALL = sorted closure modules (Python sort = byte order), then the
manifest line's EXTRA modules in order (entries starting with '@' are imports, not modules); shard k of n holds
ALL[i] with i % n == k - 1. The closure is read from the line's build (scripts/external/fetch_build.sh): every
.olean of the build except the EXTRA modules and CoverageCheck.
Check: the printed total must equal the "leanchecker shard k/n: X of TOTAL modules" line of the earlier shard log.
"""
import os
import sys


def main():
    if len(sys.argv) < 5:
        sys.exit(__doc__)
    art, line, n, mods = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    extra = None
    for l in open(os.path.join(root, 'validation', 'external_replays.txt')):
        f = [x.strip() for x in l.split('|')]
        if f and f[0] == line:
            extra = [e.split('=', 1)[0] for e in (f[-1].split() if len(f) > 7 else []) if not e.startswith('@')]
    if extra is None:
        sys.exit(f'no manifest line named {line}')
    lib = os.path.join(art, 'lib', 'lean')
    seen = []
    for d, _, fs in os.walk(lib):
        for x in fs:
            if x.endswith('.olean'):
                seen.append(os.path.relpath(os.path.join(d, x), lib)[:-6].replace(os.sep, '.'))
    closure = sorted(m for m in seen if m not in extra and m != 'CoverageCheck')
    allm = closure + [e for e in extra if e in seen]
    print(f'{line}: {len(closure)} closure modules + {len(allm) - len(closure)} extra = TOTAL {len(allm)}; {n} shards')
    bad = 0
    for m in mods:
        if m not in allm:
            print(f'NOT IN LIST: {m}'); bad = 1; continue
        i = allm.index(m)
        k = i % n + 1
        size = len(range(k - 1, len(allm), n))
        print(f'{m}: index {i}, shard {k} of {n} ({size} modules)')
    sys.exit(bad)


if __name__ == '__main__':
    main()
