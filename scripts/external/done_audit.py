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
        TARGETS[f[0]] = f[6].split() if len(f) > 6 else []
        CLOSURES[f[0]] = re.findall(r'Closure\.[A-Za-z0-9_.]+=(\S+)', f[7]) if len(f) > 7 else []
    return by_chal, readings


# Run 2026-12-12T0228Z (annex LIV): the per-claim adjudication of the 16 OPEN rows found two kinds of NOT CLOSED
# claims this script counted as open although the record settles them mechanically: (1) ELSEWHERE notes (a closure
# from the frozen target of another line of the family; coverage_sweep.py already closes these at family level,
# O106's 11 Tachikawa claims), (2) readings refuted in Lean by a closure theorem `¬ type_of% @Reader.claim` on a
# family line (O90 reader C, O141 reader C, O161 reader A). Both are now reported per claim; a refuted reading is a
# reader error, not a gap, but only the Lean refutation (compiled on a PASSED line) counts, never prose.
TARGETS, CLOSURES = {}, {}


def refuted_claims(lines):
    out = {}
    for ln in lines:
        for path in CLOSURES.get(ln, []):
            try:
                txt = open(path, encoding='utf-8').read()
            except OSError:
                continue
            for m in re.finditer(r'theorem\s+(\S+)\s*:\s*¬\s*\(?\s*type_of%\s*@([A-Za-z0-9_.]+)\s*\)?\s*:=', txt):
                out.setdefault(m.group(2), f'{m.group(1)} ({path}, line {ln})')
    return out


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
    txt = open(fn).read().strip()
    if line in COV_EXTRA:  # a coverage-only re-check replaces the replay's gate lines for this line
        txt = COV_EXTRA[line].strip()
    return txt


COV_EXTRA = {}


def coverage_only_runs(runs, cache):
    """Run 2026-12-12T0228Z (annex LIV): COVERAGE_ONLY=1 dispatches (jobs named `coverage (<line>)`) were invisible to
    this script (it reads `replay (<line>)` jobs of the status page's runs), so the 0028Z sample and this run's batches
    had to be read by hand. `--cov-runs ID ...` adds each such job's gate lines to its line (newest last)."""
    extra = {}
    for run in runs:
        fn = os.path.join(cache, f'cov_{run}.json')
        if not os.path.exists(fn):
            js = gh(f'repos/{REPO}/actions/runs/{run}/jobs?per_page=100')
            got, pending = {}, False
            for j in (json.loads(js).get('jobs', []) if js else []):
                pending = pending or j.get('status') != 'completed'
                m = re.match(r'coverage \((.+)\)$', j['name'])
                if m and j.get('status') == 'completed':
                    log = gh(f'repos/{REPO}/actions/jobs/{j["id"]}/logs') or ''
                    got[m.group(1)] = '\n'.join(re.sub(r'^\S+Z ', '', l) for l in log.splitlines()
                                                if re.search(r'COVERAGE \d+/\d+|COVERAGE (closed|NOT CLOSED)', l))
            if pending:  # a run still in progress is read again next time, not cached half-read
                for k, v in got.items():
                    if v:
                        extra[k] = extra.get(k, '') + '\n' + v
                continue
            json.dump(got, open(fn, 'w'))
        for k, v in json.load(open(fn)).items():
            if v:
                extra[k] = extra.get(k, '') + '\n' + v
    return extra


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
    ap.add_argument('--cov-runs', nargs='*', default=[])
    a = ap.parse_args()
    os.makedirs(a.cache, exist_ok=True)
    COV_EXTRA.update(coverage_only_runs(a.cov_runs, a.cache))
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
        claims, closed, elsewhere = set(), set(), {}
        for ln in lines:
            s0, run = st.get(ln, ('NONE', None))
            c = coverage(run, ln, a.cache) if run else ''
            for m in re.finditer(r'COVERAGE closed\s+(\S+)', c):
                claims.add(m.group(1)); closed.add(m.group(1))
            for m in re.finditer(r'COVERAGE NOT CLOSED\s+(\S+)([^\n]*)', c):
                claims.add(m.group(1))
                for cl, lst in re.findall(r'ELSEWHERE (\S+) on \[([^\]]*)\]', m.group(2)):
                    need = [x.strip() for x in lst.split(',') if x.strip()]
                    via = [next((l2 for l2 in lines if x in TARGETS.get(l2, [])), None) for x in need]
                    if need and all(via):
                        elsewhere.setdefault(m.group(1), f'{cl} via {",".join(sorted(set(via)))}')
        if claims:
            refuted = refuted_claims(lines)
            opn = claims - closed
            els = {x for x in opn if x in elsewhere}
            ref = {x for x in opn - els if x.split('.')[-1] in {r.split('.')[-1] for r in refuted} and
                   any(r == x or r.endswith('.' + x) or x.endswith('.' + r) for r in refuted)}
            info.append(f'FAMILY Lean gate (union over lines) {len(closed)}/{len(claims)}; open: {" ".join(sorted(opn))}')
            if els:
                info.append(f'  closed ELSEWHERE (frozen target of another family line; that line must be PASSED): '
                            + '; '.join(f'{x} by {elsewhere[x]}' for x in sorted(els)))
            if ref:
                info.append('  REFUTED in Lean (reader error, not a gap): ' + '; '.join(
                    f'{x} by {next(v for r, v in refuted.items() if r == x or r.endswith("." + x) or x.endswith("." + r))}'
                    for x in sorted(ref)))
            info.append(f'  STILL OPEN (needs a per-claim record: disclosed, undisclosed, or a closure): '
                        f'{len(opn - els - ref)}: {" ".join(sorted(opn - els - ref))}')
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
