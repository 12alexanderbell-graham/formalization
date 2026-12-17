#!/usr/bin/env python3
"""Refuse a new dispatch of kernel-heavy leanchecker work while too many such runs are still active.

  python3 scripts/external/heavy_gate.py [--max-runs 2] [--fixture runs.json]

Exit 0 (ALLOWED) or 1 (REFUSED), with the active heavy runs listed. Called by dispatch.sh before any dispatch with
KERNEL_SKIP=1 or LC_FROM_RUN (the routes that run validation/kernel_heavy.txt lines); HEAVY_QUEUE_OK=1 skips it.

Why (run 2026-12-17T2027Z, annex LIV): external.yml caps leanchecker at 8 jobs per run, but the cap is per run.
Run 1427Z dispatched three second-attempt runs of the kernel-heavy lines at once (50088862016, 50088880776,
50088900527: 24 + 24 + 72 shards, most of them 2-2.5 h each on modules that time out alone). From 15:29Z they held
all 20 of the account's runners; the decisive small replays of runs 1627Z and 1827Z (O140, O83, O125: one replay job
and four light shards each) waited behind them for hours, and two runs in a row ended without reading their own
verdicts. A heavy run is a run with an unfinished `leanchecker (NAME, k)` or `replay*(NAME)` job whose NAME is a line
of kernel_heavy.txt. With at most 2 such runs (each capped at 6 heavy leanchecker jobs for kernel_skip runs, 8 for
older ones) at least 4-8 runners stay free for everything else, and GitHub serves the older small jobs first.
"""
import argparse
import json
import os
import re
import subprocess
import sys

REPO = '12alexanderbell-graham/formalization'
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def heavy_lines():
    out = set()
    with open(os.path.join(ROOT, 'validation', 'kernel_heavy.txt')) as f:
        for line in f:
            if line.strip() and not line.startswith('#') and '|' in line:
                out.add(line.split('|')[0].strip())
    return out


def gh(path):
    r = subprocess.run(['gh', 'api', path], capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'heavy_gate: gh api {path} failed (fail closed): {r.stderr.strip()[:200]}')
    return json.loads(r.stdout)


def live_runs():
    runs = []
    for st in ('queued', 'in_progress'):
        d = gh(f'repos/{REPO}/actions/workflows/external.yml/runs?status={st}&per_page=100')
        for w in d.get('workflow_runs', []):
            jobs = []
            page = 1
            while True:
                j = gh(f'repos/{REPO}/actions/runs/{w["id"]}/jobs?per_page=100&page={page}')
                jobs += [{'name': x['name'], 'status': x['status']} for x in j.get('jobs', [])]
                if len(j.get('jobs', [])) < 100:
                    break
                page += 1
            runs.append({'id': w['id'], 'jobs': jobs})
    return runs


NAME = re.compile(r'^(?:leanchecker|replay|replay-nanoda-only) \(([^,)]+)')


def heavy_runs(runs, heavy):
    out = []
    for r in runs:
        n = 0
        for j in r['jobs']:
            m = NAME.match(j['name'])
            if m and m.group(1).strip() in heavy and j['status'] != 'completed':
                n += 1
        if n:
            out.append((r['id'], n))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-runs', type=int, default=int(os.environ.get('HEAVY_MAX_RUNS', '2')))
    ap.add_argument('--fixture', help='JSON file {"runs": [{"id": .., "jobs": [{"name": .., "status": ..}]}]} instead of the API')
    a = ap.parse_args()
    heavy = heavy_lines()
    runs = json.load(open(a.fixture))['runs'] if a.fixture else live_runs()
    hr = heavy_runs(runs, heavy)
    for rid, n in hr:
        print(f'active heavy run {rid}: {n} unfinished kernel-heavy jobs')
    if len(hr) >= a.max_runs:
        print(f'REFUSED: {len(hr)} kernel-heavy runs active (limit {a.max_runs}); dispatch later or HEAVY_QUEUE_OK=1')
        return 1
    print(f'ALLOWED: {len(hr)} kernel-heavy runs active (limit {a.max_runs})')
    return 0


if __name__ == '__main__':
    sys.exit(main())
