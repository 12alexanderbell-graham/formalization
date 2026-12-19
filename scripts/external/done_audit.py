#!/usr/bin/env python3
"""Audit the hand-written target-O verdicts against what CI printed (run 2026-12-12T0028Z, annex LIV).

  python3 scripts/external/replay_status.py --out /tmp/claude-0/STATUS_recent.md --runs 80   # newer replays
  python3 scripts/external/done_audit.py --recent /tmp/claude-0/STATUS_recent.md [--cache DIR] > out.txt   (finds every coverage-only run itself)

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

Report per row: verdict head, lines, status, coverage as CI printed it. Flags (family level, run 2026-12-12T0628Z):
  DONE-OPEN      the row says DONE and the FAMILY union lists claims STILL OPEN (not closed on any line, not closed
                 ELSEWHERE, not refuted in Lean): the row needs a per-claim record or a closure
  DONE-NOGATE    the row says DONE and no line of the family printed a Lean gate line (pre-gate text verdict only):
                 needs a COVERAGE_ONLY re-check (dispatch.sh) before the row can stand
  DONE-NOTPASSED the row says DONE but some matched line's latest replay is not PASSED
  DONE-NOEXCERPT the row says DONE but excerpt_gap.py never compared its readers' excerpt with the whole introduction
                 (run 2026-12-19T1827Z; excerpt_audit.py): it counts as NOT DONE in any total until that check runs
  NOTDONE-NOGATE the row says NOT DONE, every matched line is PASSED and no line with readings printed a Lean gate
                 line (run 2026-12-17T1627Z, annex LIV): its hand-written open items were never checked per claim; the
                 audit prints the COVERAGE_ONLY dispatch for those lines. 51 of the 68 CLOSURE QUEUE rows were in this
                 state on 2026-12-17 (the 2026-12-12 coverage sweeps covered DONE rows only).
  NOTDONE-BUT-CI the row says NOT DONE, every matched line is PASSED and the FAMILY union has no claim STILL OPEN
                 (a candidate understated verdict, like O5 on 2026-12-12: hand-check the row's other open items,
                 e.g. claims with no Lean statement, before calling it DONE)
Until run 2026-12-12T0628Z the DONE flag was per line (a line without readings, or a line whose own k < n although
the family union was complete, flagged the row): 19 of 0428Z's 32 DONE-BUT-CI rows were complete at family level.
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


ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
EXTRAS = {}


def read_adjudicated(path):
    """validation/ADJUDICATED.txt: row | claim | referee file | corrected-reading closure module | reason."""
    out = {}
    if not os.path.exists(path):
        return out
    for line in open(path, encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        f = [x.strip() for x in line.split('|')]
        if len(f) >= 4:
            out.setdefault(f[0], {})[f[1]] = (f[2], f[3])
    return out


ADJ = read_adjudicated(os.path.join(ROOT, 'validation', 'ADJUDICATED.txt'))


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
        EXTRAS[f[0]] = [e.split('=', 1)[0] for e in f[7].split()] if len(f) > 7 else []
        CLOSURES[f[0]] = re.findall(r'Closure\.[A-Za-z0-9_.]+=(\S+)', f[7]) if len(f) > 7 else []
    return by_chal, readings


# Run 2026-12-12T0228Z (annex LIV): the per-claim adjudication of the 16 OPEN rows found two kinds of NOT CLOSED
# claims this script counted as open although the record settles them mechanically: (1) ELSEWHERE notes (a closure
# from the frozen target of another line of the family; coverage_sweep.py already closes these at family level,
# O106's 11 Tachikawa claims), (2) readings refuted in Lean by a closure theorem `¬ type_of% @Reader.claim` on a
# family line (O90 reader C, O141 reader C, O161 reader A). Both are now reported per claim; a refuted reading is a
# reader error, not a gap, but only the Lean refutation (compiled on a PASSED line) counts, never prose.
TARGETS, CLOSURES = {}, {}


def read_row_claims(path='validation/ROW_CLAIMS.txt'):
    """Run 2026-12-16T0827Z (annex LIV): per-row claim map (see the file's header). Returns {row: (extra lines, filter)}
    where filter(claim) says whether a claim belongs to the row."""
    out = {}
    if not os.path.exists(path):
        return out
    for line in open(path, encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        f = [x.strip() for x in line.rstrip('\n').split('|', 2)]  # the filter regex may contain '|'
        if len(f) < 3:
            continue
        rx = f[2]
        neg = rx.startswith('!')
        pat = re.compile(rx[1:] if neg else rx) if rx else None
        def keep(claim, pat=pat, neg=neg):
            if pat is None:
                return True
            return bool(pat.search(claim.split('.')[-1])) != neg
        out[f[0]] = (f[1].split(), keep)
    return out


def refuted_claims(lines):
    out = {}
    for ln in lines:
        for path in CLOSURES.get(ln, []):
            try:
                txt = open(path, encoding='utf-8').read()
            except OSError:
                continue
            # run 2026-12-19T1427Z: a universe-explicit refutation (`¬ type_of% @Reader.claim.{u}`, O52's
            # B_nonlinear_false) did not match, so O52 read DONE-OPEN on a claim refuted in Lean
            for m in re.finditer(r'theorem\s+(\S+)\s*:\s*¬\s*\(?\s*type_of%\s*@([A-Za-z0-9_.]+?)(?:\.\{[^}]*\})?\s*\)?\s*:=', txt):
                out.setdefault(m.group(2), f'{m.group(1)} ({path}, line {ln})')
    return out


_ADDED, _CREATED = {}, {}


def replayed_since(line, module, st):
    """True iff `line`'s latest replay PASSED in a run created after the first commit putting `module=` on the manifest."""
    s0, run = st.get(line, ('NONE', None))
    if s0 != 'PASSED' or not run:
        return False
    if module not in _ADDED:
        r = subprocess.run(['git', 'log', '--format=%cI', '-S', module + '=', '--', 'validation/external_replays.txt'],
                           capture_output=True, text=True, cwd=ROOT)
        ts = [t for t in r.stdout.split() if t]
        _ADDED[module] = ts[-1] if ts else None
    if run not in _CREATED:
        js = gh(f'repos/{REPO}/actions/runs/{run}')
        _CREATED[run] = json.loads(js)['created_at'] if js else None
    a, c = _ADDED[module], _CREATED[run]
    if not a or not c:
        return False
    from datetime import datetime
    return datetime.fromisoformat(c.replace('Z', '+00:00')) > datetime.fromisoformat(a)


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
    # A coverage-only re-check replaces the replay's gate lines for this line when it is newer than the replay
    # (run 2026-12-12T0628Z: run ids increase with time; a full replay after the re-check is the newer record).
    newer = [t for rid, t in COV_EXTRA.get(line, []) if int(rid) > int(run) and t.strip()]
    if newer:
        txt = newer[-1].strip()
    return txt


COV_EXTRA = {}
ROWMAP = {}


def coverage_only_runs(runs, cache):
    """Run 2026-12-12T0228Z (annex LIV): COVERAGE_ONLY=1 dispatches (jobs named `coverage (<line>)`) were invisible to
    this script (it reads `replay (<line>)` jobs of the status page's runs), so the 0028Z sample and this run's batches
    had to be read by hand. `--cov-runs ID ...` adds each such job's gate lines to its line (newest last)."""
    extra = {}
    for run in sorted(set(runs), key=int):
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
                        extra.setdefault(k, []).append((run, v))
                continue
            json.dump(got, open(fn, 'w'))
        for k, v in json.load(open(fn)).items():
            if v:
                extra.setdefault(k, []).append((run, v))
    return extra


def discover_cov_runs(cache, since='2026-12-10T00:00:00Z'):
    """Run 2026-12-12T0628Z (annex LIV): `--cov-runs` was a hand-kept list of run ids passed from run to run; run
    0628Z reran the audit with the four ids its predecessor's README named and lost the gate lines of every earlier
    coverage-only batch (O5, O16, O20, O145, ... fell back to the pre-gate text). Find every external.yml run since
    the COVERAGE_ONLY mode existed (2026-12-10) that has a `coverage (<line>)` job; completed runs' job lists are
    cached."""
    out, page = [], 1
    while True:
        js = gh(f'repos/{REPO}/actions/workflows/external.yml/runs?per_page=100&page={page}')
        wr = json.loads(js).get('workflow_runs', []) if js else []
        if not wr:
            break
        for r in wr:
            if r['created_at'] < since:
                return out
            fn = os.path.join(cache, f'jobs_{r["id"]}.json')
            if os.path.exists(fn):
                names = json.load(open(fn))
            else:
                jj = gh(f'repos/{REPO}/actions/runs/{r["id"]}/jobs?per_page=100')
                names = [j['name'] for j in json.loads(jj).get('jobs', [])] if jj else []
                if r['status'] == 'completed':
                    json.dump(names, open(fn, 'w'))
            if any(n.startswith('coverage (') for n in names):
                out.append(str(r['id']))
        page += 1
    return out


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
    ap.add_argument('--cov-runs', nargs='*', default=[])  # extra ids; every coverage-only run is found by default
    ap.add_argument('--no-discover', action='store_true')
    a = ap.parse_args()
    os.makedirs(a.cache, exist_ok=True)
    cov_runs = a.cov_runs + ([] if a.no_discover else discover_cov_runs(a.cache))
    print(f'coverage-only runs read: {" ".join(sorted(set(cov_runs), key=int))}')
    COV_EXTRA.update(coverage_only_runs(cov_runs, a.cache))
    st = read_status('validation/EXTERNAL_REPLAY_STATUS.md')
    if a.recent:  # newer completed replays (replay_status.py --runs N into a scratch file) override the page
        for k, v in read_status(a.recent).items():
            if v[0] != 'NONE' and v[1]:
                st[k] = v
    by_chal, readings = read_manifest('validation/external_replays.txt')
    ROWMAP.update(read_row_claims())
    print(f'per-row claim map: {len(ROWMAP)} rows (validation/ROW_CLAIMS.txt)')
    flags = {'DONE-OPEN': [], 'DONE-NOGATE': [], 'DONE-NOTPASSED': [], 'DONE-NOEXCERPT': [], 'NOTDONE-BUT-CI': [],
             'NOTDONE-NOGATE': []}
    # Run 2026-12-19T1827Z (annex LIV): the coverage policy counts every numbered statement of the introduction
    # (what excerpt_gap.py lists); excerpt_audit.py lists DONE rows whose excerpt was never compared with it.
    try:
        import excerpt_audit as ea
        excerpt_checked = set(ea.checked_families())
    except Exception as e:  # loud, not silent: the flag below is then not computed
        print(f'WARNING: excerpt_audit unavailable ({e}); DONE-NOEXCERPT not computed')
        excerpt_checked = None
    nogate_lines = []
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
        if 'DONE' not in verdict:  # the index-gate table reuses row numbers (`| O9 | ... | 017 | ...`): not a verdict row
            continue
        chals = [c for c in names.get(rid, set()) | set(re.findall(r'`([A-Za-z0-9_]+)`', fam)) if c in by_chal]
        extra, keep = ROWMAP.get(rid, ([], lambda c: True))
        lines = sorted({ln for c in chals for ln in by_chal[c]} | set(extra))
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
        allpassed = all(st.get(ln, ('NONE', None))[0] == 'PASSED' for ln in lines)
        still = None  # None: no Lean gate line on any line of the family
        claims, closed, elsewhere = set(), set(), {}
        for ln in lines:
            s0, run = st.get(ln, ('NONE', None))
            c = coverage(run, ln, a.cache) if run else ''
            for m in re.finditer(r'COVERAGE closed\s+(\S+)', c):
                if not keep(m.group(1)):
                    continue
                claims.add(m.group(1)); closed.add(m.group(1))
            for m in re.finditer(r'COVERAGE NOT CLOSED\s+(\S+)([^\n]*)', c):
                if not keep(m.group(1)):
                    continue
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
            # Run 2026-12-19T1427Z (annex LIV): a reading that claims MORE than the source (reader C of O128 admits
            # non-Hausdorff manifolds) can be neither closed nor refuted when the wider claim is open mathematics. The
            # rule (PROMPT, item 2) is adjudication by a referee who sees only the source and the readings; its record
            # is validation/ADJUDICATED.txt. A claim listed there counts as settled only if the referee file exists and
            # the corrected reading's closure module is an extra module of one of the family's manifest lines.
            # Run 2026-12-19T1627Z (annex LIV): listing the module on the manifest is not compiling it. O44's corrected
            # closure counted as settled the moment it was added to O-seymour, while that line's latest PASSED replay
            # (2026-11-27) predated the module. Require a line carrying the module whose latest replay PASSED in a run
            # created after the commit that put the module on the manifest.
            adj = {x: v for x, v in ADJ.get(rid, {}).items() if x in opn - els - ref and
                   os.path.exists(os.path.join(ROOT, v[0])) and
                   any(v[1] in EXTRAS.get(l2, []) and replayed_since(l2, v[1], st) for l2 in lines)}
            pend = {x: v for x, v in ADJ.get(rid, {}).items() if x in opn - els - ref - set(adj)}
            if pend:
                info.append('  ADJUDICATED, closure not yet replayed (still open): ' + '; '.join(
                    f'{x} ({v[1]})' for x, v in sorted(pend.items())))
            still = opn - els - ref - set(adj)
            info.append(f'FAMILY Lean gate (union over lines) {len(closed)}/{len(claims)}; open: {" ".join(sorted(opn))}')
            if els:
                info.append(f'  closed ELSEWHERE (frozen target of another family line; that line must be PASSED): '
                            + '; '.join(f'{x} by {elsewhere[x]}' for x in sorted(els)))
            if ref:
                info.append('  REFUTED in Lean (reader error, not a gap): ' + '; '.join(
                    f'{x} by {next(v for r, v in refuted.items() if r == x or r.endswith("." + x) or x.endswith("." + r))}'
                    for x in sorted(ref)))
            if adj:
                info.append('  ADJUDICATED (reader defect by referee; corrected reading closed): ' + '; '.join(
                    f'{x} ({adj[x][0]}; {adj[x][1]})' for x in sorted(adj)))
            info.append(f'  STILL OPEN (needs a per-claim record: disclosed, undisclosed, or a closure): '
                        f'{len(still)}: {" ".join(sorted(still))}')
        head = re.sub(r'\s+', ' ', verdict)[:90]
        print(f'{rid} | {head}')
        for i in info:
            print('    ' + i)
        if done and still:
            flags['DONE-OPEN'].append(rid)
        if done and still is None:
            flags['DONE-NOGATE'].append(rid)
        if done and not allpassed:
            flags['DONE-NOTPASSED'].append(rid)
        if done and excerpt_checked is not None and rid not in excerpt_checked:
            flags['DONE-NOEXCERPT'].append(rid)
        if not done and allpassed and (still is not None and not still or still is None and allok):
            flags['NOTDONE-BUT-CI'].append(rid)
        if not done and allpassed and still is None and any(readings.get(ln) for ln in lines):
            flags['NOTDONE-NOGATE'].append(rid)
            nogate_lines += [ln for ln in lines if readings.get(ln)]
    for k, v in flags.items():
        v = list(dict.fromkeys(v))  # a row number listed twice in EXTERNAL_O.md is one row
        print(f'{k}: {len(v)}: {" ".join(v)}')
    if nogate_lines:
        print('NOTDONE-NOGATE re-check: COVERAGE_ONLY=1 scripts/external/dispatch.sh '
              + ' '.join(dict.fromkeys(nogate_lines)))


if __name__ == '__main__':
    main()
