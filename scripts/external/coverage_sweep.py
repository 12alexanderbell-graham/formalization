#!/usr/bin/env python3
"""Collect the statement-level coverage counts of external.yml runs, per manifest line and per DONE family.

  python3 scripts/external/coverage_sweep.py <run id> [<run id> ...] [--out <dir>]

Why (run 2026-12-10T0028Z, annex LIV): the coverage verdict became a Lean check (`coverage_check.lean`, run
2026-12-09T2228Z) after rows had recorded "coverage COMPLETE" from a text match. Every DONE row of
validation/EXTERNAL_O.md must be re-read against the Lean count; with about 120 lines that is not done by
reading logs by hand. This script reads the `COVERAGE ...` lines of every finished `replay (NAME)` or
`coverage (NAME)` job of the given runs (the newest finished job per line wins) and prints:
  * <out>/lines.tsv   line, run, job, x/y, each claim NOT CLOSED with the checker's notes
  * ELSEWHERE notes: a claim closed only from the target of another challenge module counts as closed for the
    family when that theorem is the target of a line the row names
  * <out>/families.md per DONE family (row of EXTERNAL_O.md): the lines the row names, the union of claims
                      closed on some line of the family, and every claim closed on none of them; PARTIAL when
                      a line the row names was not among the jobs read.
A claim counts as closed for a family when ANY line of the family closes it (a family's readers are often
split over lines). A line whose job printed no count is listed as UNKNOWN, never as closed.
"NOT NAMED IN THE ROW": neither the claim nor a bridge it is conditional on appears in the row text (a lead
to read first, not a finding). This is a record of CI, not a judge: what an open claim means for the verdict
is read from the row.
"""
import argparse
import collections
import json
import os
import re
import subprocess
import sys
import time

REPO = '12alexanderbell-graham/formalization'


def gh(path, raw=False, soft=False):
    for attempt in range(5):
        out = subprocess.run(['gh', 'api', path], capture_output=True, text=True)
        if out.returncode == 0:
            return out.stdout if raw else json.loads(out.stdout)
        time.sleep(3 * (attempt + 1))
    # Run 2026-12-10T0228Z (annex LIV): one job log that GitHub answered 404 (148836656124) ended the whole sweep;
    # a missing log now leaves that line UNKNOWN (never closed) and the rest is read.
    if soft:
        print(f'WARNING: gh api {path}: {out.stderr.strip()[:200]} (line left UNKNOWN)', file=sys.stderr)
        return ''
    sys.exit(f'FAIL: gh api {path}: {out.stderr.strip()[:200]}')


def jobs_of(run):
    jobs, page = [], 1
    while True:
        d = gh(f'repos/{REPO}/actions/runs/{run}/jobs?per_page=100&page={page}&filter=latest')
        jobs += d['jobs']
        if len(d['jobs']) < 100:
            return jobs
        page += 1


def parse(log):
    """-> (count 'x/y' or None, {claim: ('closed', by) | ('open', notes)})"""
    claims, count = {}, None
    for ln in log.splitlines():
        i = ln.find('COVERAGE ')
        if i < 0:
            continue
        s = ln[i + len('COVERAGE '):].strip()
        m = re.match(r'closed\s+(\S+)\s+by\s+(\S+)', s)
        if m:
            claims[m.group(1)] = ('closed', m.group(2)); continue
        m = re.match(r'NOT CLOSED\s+(\S+)\s*(.*)$', s)
        if m:
            claims[m.group(1)] = ('open', m.group(2)); continue
        m = re.match(r'(\d+)/(\d+) reading claims closed', s)
        if m:
            count = f'{m.group(1)}/{m.group(2)}'
    return count, claims


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('runs', nargs='+')
    ap.add_argument('--out', default='.')
    a = ap.parse_args()
    root = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
    best = {}  # line -> (completed_at, run, job, conclusion)
    for run in a.runs:
        for j in jobs_of(run):
            m = re.match(r'(?:replay|coverage) \((.*)\)$', j['name'])
            if not m or j['status'] != 'completed' or j['conclusion'] in ('cancelled', 'skipped'):
                continue
            k = m.group(1)
            if k not in best or (j['completed_at'] or '') > best[k][0]:
                best[k] = (j['completed_at'] or '', run, j['id'], j['conclusion'])
    res = {}
    for line, (_, run, jid, concl) in sorted(best.items()):
        log = gh(f'repos/{REPO}/actions/jobs/{jid}/logs', raw=True, soft=True)
        count, claims = parse(log)
        res[line] = (run, jid, concl, count, claims)
    os.makedirs(a.out, exist_ok=True)
    with open(os.path.join(a.out, 'lines.tsv'), 'w') as f:
        f.write('line\trun\tjob\tconclusion\tcount\topen claims (checker notes)\n')
        for line, (run, jid, concl, count, claims) in res.items():
            opn = '; '.join(f'{c} {v[1]}' for c, v in sorted(claims.items()) if v[0] == 'open')
            f.write(f'{line}\t{run}\t{jid}\t{concl}\t{count or "UNKNOWN"}\t{opn}\n')
    # families: rows of EXTERNAL_O.md whose verdict cell starts with **DONE
    names, targets = set(), {}
    for l in open(os.path.join(root, 'validation/external_replays.txt'), encoding='utf-8'):
        if l.strip() and not l.startswith('#') and '|' in l:
            cells = [x.strip() for x in l.split('|')]
            targets[cells[0]] = set(cells[6].split()) if len(cells) > 6 else set()
            if 'Readings.' in cells[-1]:
                names.add(cells[0])  # only lines that carry blind readings have a coverage count
    out = ['# Statement-level coverage of the DONE rows (generated by scripts/external/coverage_sweep.py)', '',
           f'Runs read: {", ".join(a.runs)}. A claim is closed for a family when some line of the family closes it.', '']
    tot = collections.Counter()
    for l in open(os.path.join(root, 'validation/EXTERNAL_O.md'), encoding='utf-8'):
        if not l.startswith('| O'):
            continue
        c = l.split('|')
        if len(c) < 4 or not c[3].strip().startswith('**DONE'):
            continue
        fid = c[1].strip()
        fl = [n for n in dict.fromkeys(re.findall(r'\bO-[A-Za-z0-9-]+', l)) if n in names]
        seen = [n for n in fl if n in res]
        if not seen:
            continue
        closed, opn, unknown = {}, {}, [n for n in seen if res[n][3] is None]
        for n in seen:
            for cl, v in res[n][4].items():
                if v[0] == 'closed':
                    closed[cl] = (n, v[1])
                else:
                    opn.setdefault(cl, []).append(f'{n}: {v[1]}')
        # ELSEWHERE (run 2026-12-10T0028Z): a closure that assumes only targets of other challenge modules closes
        # the claim for the family when every such target is the target of a line the row names (whose replay
        # verdict is on record in the row and in EXTERNAL_REPLAY_STATUS.md)
        fam_targets = {t: n for n in dict.fromkeys(re.findall(r'\bO-[A-Za-z0-9-]+', l)) if n in targets
                       for t in targets[n]}
        for cl, nts in opn.items():
            if cl in closed:
                continue
            for nt in nts:
                for c, lst in re.findall(r'ELSEWHERE (\S+) on \[([^\]]*)\]', nt):
                    need = [x.strip() for x in lst.split(',') if x.strip()]
                    if need and all(x in fam_targets for x in need):
                        closed[cl] = (nt.split(':')[0], f'{c} via {", ".join(fam_targets[x] for x in need)}')
                        break
                if cl in closed:
                    break
        still = {cl: v for cl, v in opn.items() if cl not in closed}
        allc = set(closed) | set(still)
        missing = [n for n in fl if n not in res]
        # a family with an unread line is PARTIAL: a claim open on the lines read may be closed on the others
        state = ('UNKNOWN' if unknown else 'PARTIAL' if missing else
                 'COMPLETE' if not still else 'INCOMPLETE')
        tot[state] += 1
        out.append(f'## {fid}: {state} ({len(closed)}/{len(allc)} claims closed; lines read: {", ".join(seen)}'
                   + (f'; lines of the row not read: {", ".join(missing)}' if missing else '')
                   + (f'; no count printed: {", ".join(unknown)}' if unknown else '') + ')')
        # Does the row name the open claim (its last component)? An open claim the row never names is the case
        # to read first: the row may present it as closed (the O124 "coverage 6/6" pattern).
        unnamed = 0
        for cl in sorted(still):
            # the claim's last name component, or a bridge Prop it is conditional on (rows name bridges)
            keys = {cl.split('.')[-1]} | {b.split('.')[-1] for nt in still[cl]
                                           for b in re.findall(r'on #\[([^\]]*)\]', nt) for b in b.split(', ')}
            keys = {k.split('.{')[0] for k in keys if k}
            named = any(re.search(r'(?<![A-Za-z0-9_])' + re.escape(k) + r'(?![A-Za-z0-9_])', l) for k in keys)
            unnamed += not named
            out.append(f'- NOT CLOSED `{cl}` ({"named in the row" if named else "NOT NAMED IN THE ROW"}): '
                       f'{" | ".join(still[cl])[:400]}')
        if unnamed:
            tot['open claims not named in their row'] += unnamed
        out.append('')
    out.insert(4, 'Families: ' + ', '.join(f'{k} {v}' for k, v in sorted(tot.items())) + '.')
    out.insert(5, '')
    with open(os.path.join(a.out, 'families.md'), 'w') as f:
        f.write('\n'.join(out) + '\n')
    print('\n'.join(out[:6]))


if __name__ == '__main__':
    main()
