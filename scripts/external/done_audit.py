#!/usr/bin/env python3
"""Audit the hand-written target-O verdicts against what CI printed (run 2026-12-12T0028Z, annex LIV).

  python3 scripts/external/replay_status.py --out /tmp/claude-0/STATUS_recent.md --runs 80   # newer replays
  python3 scripts/external/done_audit.py --recent /tmp/claude-0/STATUS_recent.md [--cache DIR] > out.txt

Why: stale_verdicts.py skips DONE rows, and PROMPT says a DONE row must not lean on anything weaker than the Lean
coverage gate; on 2026-12-12 only 15 of 83 DONE rows had every reading claim closed by the gate on CI (47 rested on
the pre-gate text verdict, 16 had claims the gate lists NOT CLOSED), and O5 sat NOT DONE with 9/9 closed.
The FAMILY line of each row is the union of the gate's per-claim lines over all the family's manifest lines
(a family's closures are often split over lines, so one line's k < n is not by itself a gap).

For every row of validation/EXTERNAL_O.md (DONE rows included: stale_verdicts.py skips them), match its manifest
lines by challenge name (as stale_verdicts.py does), take each line's latest completed replay from
validation/EXTERNAL_REPLAY_STATUS.md, fetch that run's replay job log with `gh api`, and extract the coverage
lines the replay printed: the Lean gate ("COVERAGE k/n reading claims closed", coverage_check.lean, since
2026-12-09T2228Z) and the older text match ("coverage of the blind readings ...: COMPLETE|INCOMPLETE ...").
Also records whether the line has readings at all (field 8 has a Readings.* module).

Report per row: verdict head, lines, status, coverage as CI printed it. Flags:
  DONE-BUT-CI   the row says DONE but some matched line is not PASSED, has no readings, or its latest replay
                printed no complete coverage (k < n, INCOMPLETE, or no coverage line at all)
  NOTDONE-BUT-CI the row says NOT DONE, every matched line is PASSED with readings and printed complete
                coverage (a candidate understated verdict, like O5 on 2026-12-12: hand-check the row's other
                open items, e.g. claims with no Lean statement, before calling it DONE)
"""
import argparse, json, os, re, subprocess, sys

REPO = '12alexanderbell-graham/formalization'


def read_status(path):
    st = {}
    for line in open(path, encoding='utf-8'):
        m = re.match(r'^\| ([A-Za-z0-9][^|]*?) \| (PASSED|RUNNING|PARTIAL|FAILED|NONE) \| (?:\[(\d+)\])?', line)
        if m:
            st[m.group(1).strip()] = (m.group(2), m.group(3))
    return st


def read_manifest(path):
    by_chal, readings = {}, {}
    for line in open(path, encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        f = [x.strip() for x in line.rstrip('\n').split('|')]
        if len(f) < 6:
            continue
        by_chal.setdefault(f[5].split('.')[-1], []).append(f[0])
        readings[f[0]] = len(f) > 7 and 'Readings.' in f[7]
    return by_chal, readings


def gh(path):
    r = subprocess.run(['gh', 'api', path], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def coverage(run, line, cache):
    if not run:
        return 'no run'
    fn = os.path.join(cache, f'{run}_{line}.v2.txt')
    if not os.path.exists(fn):
        js = gh(f'repos/{REPO}/actions/runs/{run}/jobs?per_page=100')
        txt = ''
        if js:
            for j in json.loads(js).get('jobs', []):
                if j['name'] == f'replay ({line})':
                    log = gh(f'repos/{REPO}/actions/jobs/{j["id"]}/logs') or ''
                    txt = '\n'.join(re.sub(r'^\S+Z ', '', l) for l in log.splitlines()
                                    if re.search(r'COVERAGE \d+/\d+|COVERAGE (closed|NOT CLOSED)|coverage of the blind readings', l))
                    txt = txt or 'NO COVERAGE LINE'
        open(fn, 'w').write(txt or 'NO REPLAY JOB')
    return open(fn).read().strip()


def complete_cov(c):
    m = re.findall(r'COVERAGE (\d+)/(\d+)', c)
    if m:
        k, n = m[-1]
        return k == n and int(n) > 0
    return bool(re.search(r'coverage of the blind readings[^\n]*: COMPLETE', c))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cache', default='/tmp/claude-0/covaudit')
    ap.add_argument('--recent', default=None)
    a = ap.parse_args()
    os.makedirs(a.cache, exist_ok=True)
    st = read_status('validation/EXTERNAL_REPLAY_STATUS.md')
    if a.recent:  # newer completed replays (replay_status.py --runs N into a scratch file) override the page
        for k, v in read_status(a.recent).items():
            if v[0] != 'NONE' and v[1]:
                st[k] = v
    by_chal, readings = read_manifest('validation/external_replays.txt')
    flags = {'DONE-BUT-CI': [], 'NOTDONE-BUT-CI': []}
    names = {}  # every challenge named on any line of the row's number (the index table names more)
    for row in open('validation/EXTERNAL_O.md', encoding='utf-8'):
        m = re.match(r'^\| (O\d+)[ |]', row)
        if m:
            names.setdefault(m.group(1), set()).update(re.findall(r'`([A-Za-z0-9_]+)`', row.split(' | ')[1] if ' | ' in row else ''))
    for row in open('validation/EXTERNAL_O.md', encoding='utf-8'):
        if not re.match(r'^\| O\d+ \|', row):
            continue
        f = row.split(' | ')
        rid, fam, verdict = f[0].strip('| '), f[1], f[2]
        chals = [c for c in names.get(rid, set()) | set(re.findall(r'`([A-Za-z0-9_]+)`', fam)) if c in by_chal]
        lines = sorted({ln for c in chals for ln in by_chal[c]})
        if not lines:
            continue
        done = verdict.startswith('**DONE')
        info = []
        allok = True
        for ln in lines:
            s, run = st.get(ln, ('NONE', None))
            c = coverage(run, ln, a.cache) if s == 'PASSED' or run else 'no run'
            ok = s == 'PASSED' and readings.get(ln) and complete_cov(c)
            allok = allok and bool(ok)
            info.append(f'{ln} {s} run={run} readings={readings.get(ln)} cov=[{c.replace(chr(10), " / ")}]')
        claims, closed = set(), set()
        for ln in lines:
            s0, run = st.get(ln, ('NONE', None))
            c = coverage(run, ln, a.cache) if run else ''
            for m in re.finditer(r'COVERAGE closed\s+(\S+)', c):
                claims.add(m.group(1)); closed.add(m.group(1))
            for m in re.finditer(r'COVERAGE NOT CLOSED\s+(\S+)', c):
                claims.add(m.group(1))
        if claims:
            info.append(f'FAMILY Lean gate (union over lines) {len(closed)}/{len(claims)}; open: {" ".join(sorted(claims - closed))}')
        head = re.sub(r'\s+', ' ', verdict)[:90]
        print(f'{rid} | {head}')
        for i in info:
            print('    ' + i)
        if done and not allok:
            flags['DONE-BUT-CI'].append(rid)
        if not done and allok:
            flags['NOTDONE-BUT-CI'].append(rid)
    for k, v in flags.items():
        print(f'{k}: {len(v)}: {" ".join(v)}')


if __name__ == '__main__':
    main()
