#!/usr/bin/env python3
"""Generate validation/EXTERNAL_REPLAY_STATUS.md: the latest completed replay of every manifest line of
validation/external_replays.txt, read from GitHub Actions (workflow external.yml), with its leanchecker shards.

  python3 scripts/external/replay_status.py [--out validation/EXTERNAL_REPLAY_STATUS.md] [--runs 300]

Why (run 2026-12-02T0028Z, annex LIV): verdict lines in validation/EXTERNAL_*.md were updated by hand when a
run happened to read a finished CI run. Run 2026-11-27T1828Z was cut off with about 40 replays finished
after it last looked; five days later 17 lines had a failed leanchecker shard, 8 a failed replay and 4 no
replay at all, and no file said so. This page is generated from the CI record itself, so the status of
every line can be read (and re-dispatched) without reconstructing it from run logs.

Status per line, from the most recent run in which the line's `replay (NAME)` job completed:
  PASSED      replay job succeeded and every leanchecker shard of that run succeeded
  RUNNING     replay job succeeded (match, axioms, nanoda); leanchecker shards still running
  PARTIAL     replay job succeeded (match, axioms, nanoda) but a leanchecker shard failed or did not run
  FAILED      replay job failed; the first FAIL/BLOCKER/NON-STANDARD line of its log is shown (if the log
              is still kept), else "log expired"
  NONE        no completed replay of this line in the runs read
One-kernel replays (run 2026-12-17T0827Z, annex LIV): jobs `replay-nanoda-only (NAME)` (external.yml input kernel_skip,
lines of validation/kernel_heavy.txt) never enter the table above: a line they pass stays FAILED/NONE there. They get
their own table, status PASSED-NANODA-ONLY (replay job and every leanchecker shard succeeded; the modules compiled
with the Lean kernel skipped were checked by nanoda alone and left out of leanchecker), RUNNING, PARTIAL or FAILED.
A PASSED from an earlier run is kept when a later run of the same line was cancelled (cancelled jobs are
not completions). The page is a record of CI, not a judge: a verdict still needs its statement closures.
"""
import argparse
import collections
import json
import os
import re
import subprocess
import sys

REPO = '12alexanderbell-graham/formalization'


def api(path):
    # Run 2026-12-02T1628Z (annex LIV): the API answered HTTP 502 for minutes at a time on 2026-12-02; one failed
    # page silently dropped a whole run's jobs and turned RUNNING/PARTIAL lines into NONE. Retry, then stop loudly.
    import time
    for attempt in range(6):
        out = subprocess.run(['gh', 'api', path], capture_output=True, text=True)
        if out.returncode == 0:
            return json.loads(out.stdout)
        time.sleep(10 * (attempt + 1))
    sys.exit(f'cannot read {path} from the GitHub API after 6 attempts: the page would be incomplete, not written')


def log_reason(job_id):
    out = subprocess.run(['gh', 'api', f'repos/{REPO}/actions/jobs/{job_id}/logs'], capture_output=True, text=True)
    if out.returncode != 0 or not out.stdout:
        return 'log expired'
    keys = ('FAIL', 'BLOCKER', 'NON-STANDARD', 'shutdown signal', 'Killed', 'exceeded the maximum execution time')
    for line in out.stdout.splitlines():
        if any(k in line for k in keys) and 'DEP0' not in line:
            return line[29:].strip()[:200] if re.match(r'\d{4}-', line) else line.strip()[:200]
    return 'no FAIL line (cancelled or infrastructure)'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default='validation/EXTERNAL_REPLAY_STATUS.md')
    # Run 2026-12-16T0627Z (auditor proposal, annex LIV): the default was 300 runs. external.yml had 348 runs on
    # 2026-12-16; with 300, the 48 oldest fell out of the window, and every line whose last full PASSED was among them
    # while a newer run left it PARTIAL (the push-triggered re-replay 47140047303, leanchecker never ran) read
    # PARTIAL: 27 lines PASSED on the 2026-12-12 page (S-egyptian, O-catalan's family O-qrh-*, O-ostmann, ...) turned
    # PARTIAL with no new CI event, and the page then fed done_audit.py and stale_verdicts.py. A status read from a
    # truncated record is not the CI record. Default 0 = every run; a smaller window is printed in the page header.
    ap.add_argument('--runs', type=int, default=0)
    a = ap.parse_args()
    root = subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], text=True).strip()
    names = [l.split(' | ')[0].strip() for l in open(os.path.join(root, 'validation/external_replays.txt'))
             if l.strip() and not l.startswith('#')]
    runs = []
    page = 1
    total = (api(f'repos/{REPO}/actions/workflows/external.yml/runs?per_page=1') or {}).get('total_count', 0)
    want = total if a.runs <= 0 else min(a.runs, total)
    while len(runs) < want:
        d = api(f'repos/{REPO}/actions/workflows/external.yml/runs?per_page=100&page={page}')
        if not d or not d['workflow_runs']:
            break
        runs += d['workflow_runs']
        page += 1
    if not runs:
        print('cannot read the CI record (gh api failed)'); sys.exit(1)
    in_progress = [r['id'] for r in runs if r['status'] != 'completed']
    # a replay job's conclusion is final even while its run is still in progress (shards may still be running)
    runs = sorted(runs, key=lambda r: r['created_at'])
    latest, nk_latest = {}, {}
    covered = {}
    parsed = []
    jobids = {}
    for r in runs:
        jobs, p = [], 1
        while True:
            # per_page=30: on runs with several attempts the API answered 502 to pages of 100 every time (run
            # 46783431424, 2026-12-02 20:20Z) and 200 to pages of 30
            d = api(f"repos/{REPO}/actions/runs/{r['id']}/jobs?per_page=30&page={p}&filter=all")
            if not d:
                break
            jobs += d['jobs']
            if len(d['jobs']) < 30:
                break
            p += 1
        # Run 2026-12-02T1628Z (annex LIV): a lost leanchecker shard is re-run alone (`gh api -X POST
        # .../actions/jobs/<id>/rerun`, same run, same build artifact); the default job listing then returns only
        # the latest attempt's jobs (the re-run shard), and the line's replay job would vanish from this run.
        # List every attempt and keep, per job name, the most recent attempt.
        # Run 2026-12-04T1028Z (annex LIV): after `rerun-failed-jobs` the API listed, for attempt 3 of run
        # 47291313895, five phantom `queued` copies of the re-run shard beside its completed one (same name, same
        # attempt); the first copy won and O-ugames-dfvs read RUNNING though the shard had PASSED. Within an
        # attempt, a completed job now wins over a queued one, then the larger job id.
        def rank(j):
            return ((j.get('run_attempt') or 1), j.get('status') == 'completed', j.get('id') or 0)
        best = {}
        for j in jobs:
            k = j['name']
            if k not in best or rank(j) > rank(best[k]):
                best[k] = j
        jobs = list(best.values())
        rep, lc, nk = {}, collections.defaultdict(dict), {}
        lcjob = collections.defaultdict(dict)
        for j in jobs:
            m = re.match(r'replay \((.*)\)$', j['name'])
            if m:
                rep[m.group(1)] = j
            m = re.match(r'replay-nanoda-only \((.*)\)$', j['name'])
            if m:
                nk[m.group(1)] = j
            m = re.match(r'leanchecker \((.*), (\d+)\)$', j['name'])
            if m:
                lc[m.group(1)][int(m.group(2))] = j['conclusion'] or j['status']
                lcjob[m.group(1)][int(m.group(2))] = j['id']
        parsed.append((r, rep, nk, lc))
        jobids[r['id']] = lcjob
    # Run 2026-12-17T1227Z (annex LIV): a run dispatched with lc_from_run (external.yml) has no replay job; its
    # leanchecker shards re-check, with the current scripts, chosen shards of the build that the named earlier run's
    # replay job made. Their results count as that earlier run's shards (a later such run overrides an earlier one,
    # shard by shard); its run name is "External replay: leanchecker shards of run <id> (<lines>)".
    # Run 2026-12-19T1427Z (annex LIV): merged BY INDEX, a re-run at another shard count was misread: O-qrh-hecke's
    # base shard 1 of 4 failed and its two unchecked modules passed in shards 25 and 29 of 32 (run 50488312126); the
    # page read "1:failure ... 25:ok 29:ok" (PARTIAL), and a re-run of shard 1 of 32 would have overwritten base shard
    # 1 of 4, eight times its size, with a PASS. Now a re-run shard is merged by index only at the base run's shard
    # count (read from its log header); at another count it covers a failed base shard only when lc_cover.py finds
    # every module that shard left unconfirmed in a PASSED re-run shard's slice (shown as "k:ok(cover)").
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import lc_cover
    extra = collections.defaultdict(lambda: collections.defaultdict(dict))
    for r, rep, nk, lc in parsed:
        m = re.search(r'leanchecker shards of run (\d+)', r.get('display_title') or r.get('name') or '')
        if m and not rep and not nk:
            for n, sh in lc.items():
                for k, v in sh.items():
                    extra[int(m.group(1))][n][k] = (v, jobids[r['id']][n].get(k))
    for r, rep, nk, lc in parsed:
        for n, ex in extra.get(r['id'], {}).items():
            nbase = len(lc.get(n, {}))
            same, other = {}, {}
            for k, (v, jid) in ex.items():
                h = lc_cover.header([lc_cover.strip_ts(l) for l in lc_cover.job_log(jid).splitlines()]) if jid else None
                (same if h is None or h[1] == nbase else other)[k] = (v, jid, h)
            for k, (v, jid, h) in same.items():
                lc[n][k] = v
            for b, v in list(lc.get(n, {}).items()):
                if v == 'success' or not nbase:
                    continue
                cov = [jid for k, (v2, jid, h) in other.items() if v2 == 'success' and (h[0] - 1) % nbase == b - 1]
                base_job = jobids[r['id']][n].get(b)
                if cov and base_job and lc_cover.cover(lc_cover.job_log(base_job), [lc_cover.job_log(j) for j in cov])[0]:
                    lc[n][b] = 'success'
                    covered.setdefault((r['id'], n), set()).add(b)
        for n, j in rep.items():
            if j['conclusion'] not in ('success', 'failure'):
                continue
            shards = dict(sorted(lc.get(n, {}).items()))
            if j['conclusion'] == 'success':
                if shards and all(v == 'success' for v in shards.values()):
                    st = 'PASSED'
                elif r['status'] != 'completed' or any(v in ('in_progress', 'queued', 'waiting', 'pending')
                                                       for v in shards.values()):
                    st = 'RUNNING'
                else:
                    st = 'PARTIAL'
            else:
                st = 'FAILED'
            if n in latest and latest[n]['status'] == 'PASSED' and st not in ('PASSED',) and j['conclusion'] != 'failure' and st != 'RUNNING':
                continue
            latest[n] = {'run': r['id'], 'date': r['created_at'][:16].replace('T', ' '), 'sha': r['head_sha'][:7],
                         'status': st, 'job': j['id'], 'shards': shards}
        for n, j in nk.items():
            if j['conclusion'] not in ('success', 'failure'):
                continue
            shards = dict(sorted(lc.get(n, {}).items()))
            if j['conclusion'] == 'failure':
                st = 'FAILED'
            elif shards and all(v == 'success' for v in shards.values()):
                st = 'PASSED-NANODA-ONLY'
            elif r['status'] != 'completed' or any(v in ('in_progress', 'queued', 'waiting', 'pending') for v in shards.values()):
                st = 'RUNNING'
            else:
                st = 'PARTIAL'
            nk_latest[n] = {'run': r['id'], 'date': r['created_at'][:16].replace('T', ' '), 'sha': r['head_sha'][:7],
                            'status': st, 'job': j['id'], 'shards': shards}
    for n, i in list(latest.items()) + list(nk_latest.items()):
        if i['status'] == 'FAILED':
            i['reason'] = log_reason(i['job'])
    rows = []
    count = collections.Counter()
    for n in names:
        i = latest.get(n)
        if not i:
            count['NONE'] += 1
            rows.append(f'| {n} | NONE | | | |')
            continue
        count[i['status']] += 1
        cv = covered.get((i['run'], n), set())
        sh = ' '.join(f"{k}:{('ok(cover)' if k in cv else 'ok') if v == 'success' else v}"
                      for k, v in i['shards'].items()) or '-'
        note = i.get('reason', '')
        rows.append(f"| {n} | {i['status']} | [{i['run']}](https://github.com/{REPO}/actions/runs/{i['run']}) "
                    f"{i['date']} ({i['sha']}) | {sh} | {note} |")
    redo = [n for n in names if n not in latest or latest[n]['status'] != 'PASSED']
    with open(os.path.join(root, a.out), 'w') as f:
        f.write('# External replay status (generated)\n\n')
        f.write('Generated by `scripts/external/replay_status.py` from the GitHub Actions record of `external.yml`; '
                'do not edit by hand. A line is PASSED only when its replay job (build, declaration match, axioms '
                'with the program\'s closure modules, nanoda) and every leanchecker shard of the same run '
                'succeeded. A verdict also needs its statement closures (`validation/EXTERNAL_*.md`).\n\n')
        f.write(f"Manifest lines: {len(names)}. " + ', '.join(f'{k} {count[k]}' for k in
                ('PASSED', 'RUNNING', 'PARTIAL', 'FAILED', 'NONE')) + '.')
        f.write(f" Runs read: {len(runs)} of {total}" + (" (every run)." if len(runs) >= total else
                " (TRUNCATED: older runs not read; a line can read PARTIAL/NONE here though it PASSED earlier)."))
        if in_progress:
            f.write(f" Runs in progress when generated: {', '.join(map(str, in_progress))}.")
        f.write('\n\n| line | status | latest completed replay | leanchecker shards | failure |\n|---|---|---|---|---|\n')
        f.write('\n'.join(rows) + '\n\n')
        f.write('Not PASSED (dispatch with `only`): ' + (' '.join(redo) if redo else 'none') + '\n')
        if nk_latest:
            f.write('\n## One-kernel replays (kernel_heavy.txt lines; never PASSED)\n\n'
                    'Jobs `replay-nanoda-only (NAME)`: outside modules that the official Lean kernel cannot check in a '
                    'runner\'s memory were compiled with the kernel skipped, checked by nanoda alone (every declaration, '
                    'after a planted control) and left out of leanchecker; the job log names them. The line keeps its '
                    'status in the table above.\n\n| line | status | run | leanchecker shards | failure |\n|---|---|---|---|---|\n')
            for n in sorted(nk_latest):
                i = nk_latest[n]
                sh = ' '.join(f"{k}:{'ok' if v == 'success' else v}" for k, v in i['shards'].items()) or '-'
                f.write(f"| {n} | {i['status']} | [{i['run']}](https://github.com/{REPO}/actions/runs/{i['run']}) "
                        f"{i['date']} ({i['sha']}) | {sh} | {i.get('reason', '')} |\n")
    print(f"wrote {a.out}: " + ', '.join(f'{k} {count[k]}' for k in ('PASSED', 'RUNNING', 'PARTIAL', 'FAILED', 'NONE')))


if __name__ == '__main__':
    main()
