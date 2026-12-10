#!/usr/bin/env python3
"""Report outside releases that moved past the revision the program pins them at (run 2026-12-10T1228Z, annex LIV).

  python3 scripts/external/release_watch.py [--manifest validation/external_replays.txt] [--clone URL=DIR ...]

Why: OpenAI's release (github.com/openai/math) added family 381 on 2026-12-04 (commit 231fff3d8, "Add six manuscripts
on exotic four-spheres and the accompanying Lean formalization": a claimed disproof of the smooth four-dimensional
Poincaré conjecture with a Lean proof). Every run from 2026-12-04 to 2026-12-10T1028Z (about thirty) cloned the
release and checked out the pin 3344da5 by hand, so none saw the new head; the first run to look at `git log` of the
clone found it six days later. Nothing compared the pinned revision with the remote head.
How: for every repository URL in the replay manifest, the newest pinned revision (the one most manifest lines use is
not enough: a line can be re-pinned) is compared with `git ls-remote <url> HEAD`. A remote head that is not pinned by
any line is printed as MOVED. With --clone URL=DIR (a local clone of that URL), the script fetches it and lists the
commits after the newest pinned revision that is an ancestor of the head, and the comparator challenges
(`ComparatorChallenges/*.json`) and index families (`<a name="family-NNN">`) they add: those are new targets. Without
--clone it makes a blobless clone in a temporary directory. For every repository it also lists the Lean projects
(directories with a lakefile) that no manifest line targets (UNTARGETED): Anthropic's formal-math repository held five
such projects on 2026-12-10 (ETH refuted, VP ≠ VNP, 3SUM/APSP, lattices, invariant subspace problem) while the program
replayed only zeta23 from it.
Called by scripts/start_run.sh. A report, not a judge. Exit 0 always (network failures are printed).
"""
import argparse
import collections
import os
import re
import subprocess
import tempfile


def git(*args, cwd=None):
    r = subprocess.run(['git', *args], cwd=cwd, capture_output=True, text=True)
    return r.returncode, r.stdout.strip(), r.stderr.strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--manifest', default='validation/external_replays.txt')
    ap.add_argument('--clone', action='append', default=[], help='URL=DIR of a local clone')
    a = ap.parse_args()
    clones = dict(c.split('=', 1) for c in a.clone)
    pins = collections.defaultdict(collections.Counter)
    subdirs = collections.defaultdict(set)
    for l in open(a.manifest, encoding='utf-8'):
        if l.startswith('#') or not l.strip():
            continue
        f = [x.strip() for x in l.split('|')]
        if len(f) >= 4:
            pins[f[1]][f[2]] += 1
            subdirs[f[1]].add(f[3].strip('/') or '.')
    for url, revs in sorted(pins.items()):
        rc, out, err = git('ls-remote', url, 'HEAD')
        if rc != 0 or not out:
            print(f'UNREACHABLE {url}: {err[:200]}')
            continue
        head = out.split()[0]
        d = clones.get(url)
        if not d or not os.path.isdir(d):
            # A blobless clone is cheap (trees only; file contents fetched on demand) and lets the script list
            # what was added and which Lean projects of the repository no manifest line targets.
            d = os.path.join(tempfile.mkdtemp(prefix='release_watch_'), 'r')
            rc, _, err = git('clone', '-q', '--filter=blob:none', '--no-checkout', url, d)
            if rc != 0:
                print(f'  clone failed: {err[:200]}')
                d = None
        else:
            git('fetch', '-q', 'origin', cwd=d)
        if d:
            _, tree, _ = git('ls-tree', '-r', '--name-only', head, cwd=d)
            projects = sorted({os.path.dirname(t) or '.' for t in tree.splitlines()
                               if os.path.basename(t) in ('lakefile.toml', 'lakefile.lean')
                               and '/.lake/' not in t and not t.startswith('.lake/')})
            untargeted = [p for p in projects if p not in subdirs[url]]
            if untargeted:
                print(f'UNTARGETED Lean projects of {url} at {head[:9]} (no manifest line): {" ".join(untargeted)}')
        if head in revs:
            print(f'current {url} at {head[:9]} ({revs[head]} lines)')
            continue
        pinned = ', '.join(f'{r[:9]} ({n})' for r, n in revs.most_common())
        print(f'MOVED {url}: remote HEAD {head[:9]} is pinned by no line; pinned: {pinned}')
        if not d:
            continue
        base = None
        for r, _ in revs.most_common():
            if git('merge-base', '--is-ancestor', r, head, cwd=d)[0] == 0:
                if base is None or git('merge-base', '--is-ancestor', base, r, cwd=d)[0] == 0:
                    base = r
        if base is None:
            print('  no pinned revision is an ancestor of the head (history rewritten?)')
            continue
        _, log, _ = git('log', '--format=  %h %ad %s', '--date=short', f'{base}..{head}', cwd=d)
        print(f'  commits after {base[:9]}:')
        print(log)
        _, names, _ = git('diff', '--name-status', base, head, '--', 'lean/ComparatorChallenges', cwd=d)
        new = [n.split('\t')[1] for n in names.splitlines() if n.startswith('A') and n.endswith('.json')]
        chg = [n.split('\t')[1] for n in names.splitlines() if n.startswith('M') and n.endswith('.lean')]
        print(f'  new comparator challenges: {" ".join(os.path.basename(x) for x in new) or "none"}')
        if chg:
            print(f'  CHANGED frozen challenges (re-check every verdict on them): {" ".join(os.path.basename(x) for x in chg)}')
        _, diff, _ = git('diff', base, head, '--', 'CONTENTS.md', cwd=d)
        fams = sorted(set(re.findall(r'^\+.*name="family-(\d+)"', diff, re.M)), key=int)
        print(f'  new index families: {" ".join(fams) or "none"}')


if __name__ == '__main__':
    main()
