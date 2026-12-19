#!/usr/bin/env python3
"""Does a leanchecker re-run at ANOTHER shard count cover what a failed shard left unchecked? (run 2026-12-19T1427Z,
annex LIV)

    python3 scripts/external/lc_cover.py <base job id> <re-run job id> [<re-run job id> ...]
    python3 scripts/external/lc_cover.py --control          # parser controls on planted logs: must print 4 PASS

Why: O-qrh-hecke shard 1 of 4 in run 50469321226 failed on our tooling (the retry of `Detector` and
`WholePriorityRays` was cut off by the step limit), and the two modules were re-checked in shards 25 and 29 of 32 of
run 50488312126 (lc_from_run, lc_shards 32). replay_status.py merged re-run shards into the base run BY INDEX, so the
page showed "1:failure 2:ok 3:ok 4:ok 25:ok 29:ok" (PARTIAL), and a re-run of shard 1 of 32 would have overwritten
base shard 1 of 4 (a superset, eight times larger) with its result: a PASSED the CI record does not support. Shard k of
n holds the modules with index i % n == k - 1 (replay.sh, shard_of.py), so only module names can say what a re-run at
another count covers. This reads the logs.

What a log says (replay.sh):
* header of each attempt: "leanchecker shard k/n: X of TOTAL modules";
* the LAST attempt of a failed shard: "one-at-a-time retry order (...): m1 m2 ..." lists every module the batch phase
  left unconfirmed (failed in the first attempt, or in a failed batch); those passed in the retry print
  "PASS module: m" (from this run on; before, a pass printed nothing, so every listed module counts as unconfirmed);
  "FAIL module: m (exit N...)" with N other than 124 (timeout) and 137 (killed) is a REJECTION: never coverable;
  no retry-order line in the last attempt (cut off during its batch phase) = unknown: not coverable;
* a PASSED shard checked every module of its slice; the slice's names are the modules of its "batch [...]" lines plus
  its "straight to the single-module retry" line; the count must equal the header's X, else unknown.
COVERED when every unconfirmed module of the base shard is in a PASSED re-run shard's slice. Prints one line
"COVERED <base job> by <jobs>" or "NOT COVERED <base job>: <reason>"; exit 0 only when covered.
"""
import re
import subprocess
import sys

REPO = '12alexanderbell-graham/formalization'
HDR = re.compile(r'leanchecker shard (\d+)/(\d+): (\d+) of (\d+) modules')
BATCH = re.compile(r'batch \[([^\]]*)\]')
ORDER = re.compile(r'one-at-a-time retry order \([^)]*\): (.*)$')
STRAIGHT = re.compile(r'straight to the single-module retry \(failed in the first attempt\): (.*)$')
PASSM = re.compile(r'PASS module: (\S+)')
FAILM = re.compile(r'FAIL module: (\S+) \(exit (\d+)')


def strip_ts(line):
    return line[29:] if re.match(r'\d{4}-\d\d-\d\dT', line) else line


def job_log(job):
    out = subprocess.run(['gh', 'api', f'repos/{REPO}/actions/jobs/{job}/logs'], capture_output=True, text=True)
    return out.stdout if out.returncode == 0 else ''


def last_attempt(lines):
    idx = [k for k, l in enumerate(lines) if HDR.search(l)]
    return lines[idx[-1]:] if idx else []


def header(lines):
    for l in lines:
        m = HDR.search(l)
        if m:
            return tuple(int(x) for x in m.groups())
    return None


def unconfirmed(text):
    """(set of modules the failed shard left unconfirmed, None) or (None, reason)."""
    lines = [strip_ts(l) for l in text.splitlines()]
    if not header(lines):
        return None, 'no shard header (log expired?)'
    for l in lines:
        m = FAILM.search(l)
        if m and m.group(2) not in ('124', '137'):
            return None, f'module {m.group(1)} REJECTED or errored (exit {m.group(2)}): never coverable'
    last = last_attempt(lines)
    order = None
    for l in last:
        m = ORDER.search(l)
        if m:
            order = m.group(1).split()
    if order is None:
        return None, 'the last attempt printed no retry order (cut off during its batch phase): unknown'
    passed = {m.group(1) for l in last for m in [PASSM.search(l)] if m}
    return set(order) - passed, None


def slice_of(text):
    """(set of modules of a PASSED shard, (k, n)) or (None, reason)."""
    lines = [strip_ts(l) for l in text.splitlines()]
    h = header(lines)
    if not h:
        return None, 'no shard header (log expired?)'
    if not any(re.search(r'== leanchecker shard \d+/\d+ PASSED', l) for l in lines):
        return None, 'not a PASSED shard log'
    mods = set()
    for l in lines:
        for m in BATCH.finditer(l):
            mods.update(m.group(1).split())
        m = STRAIGHT.search(l)
        if m:
            mods.update(m.group(1).split())
    if len(mods) != h[2]:
        return None, f'slice names {len(mods)} modules, header says {h[2]}: unknown'
    return mods, (h[0], h[1])


def cover(base_text, rerun_texts):
    need, why = unconfirmed(base_text)
    if need is None:
        return False, why
    have = set()
    for t in rerun_texts:
        s, info = slice_of(t)
        if s is None:
            continue
        have |= s
    miss = sorted(need - have)
    if miss:
        return False, f'{len(miss)} unconfirmed module(s) in no PASSED re-run shard: {" ".join(miss[:5])}'
    return True, f'{len(need)} unconfirmed module(s), all in PASSED re-run shards'


def control():
    base = ("leanchecker shard 1/4: 6 of 24 modules\nleanchecker: 2/6 modules; batch [A B] 1 s\n"
            "leanchecker shard 1/4: 6 of 24 modules\nleanchecker: resuming: 2 of 6 modules passed in the first attempt\n"
            "leanchecker: one-at-a-time retry order (smallest .olean first): C D\nPASS module: C (retry, 3 s)\n")
    good = ("leanchecker shard 2/8: 2 of 24 modules\nleanchecker: 2/2 modules; batch [D E] 1 s\n"
            "== leanchecker shard 2/8 PASSED\n")
    short = ("leanchecker shard 2/8: 3 of 24 modules\nleanchecker: 2/3 modules; batch [D E] 1 s\n"
             "== leanchecker shard 2/8 PASSED\n")
    rej = base + "FAIL module: D (exit 1)\n"
    cases = [('covered', cover(base, [good])[0] is True),
             ('slice count mismatch is unknown', cover(base, [short])[0] is False),
             ('rejection never covered', cover(rej, [good])[0] is False),
             ('no retry order is unknown', cover("leanchecker shard 1/4: 6 of 24 modules\n", [good])[0] is False)]
    for name, ok in cases:
        print(('PASS' if ok else 'FAIL') + ': ' + name)
    return 0 if all(ok for _, ok in cases) else 1


def main(argv):
    if argv[1:] == ['--control']:
        return control()
    if len(argv) < 3:
        print(__doc__)
        return 2
    base = job_log(argv[1])
    ok, why = cover(base, [job_log(j) for j in argv[2:]])
    print(('COVERED ' if ok else 'NOT COVERED ') + argv[1] + (' by ' + ' '.join(argv[2:]) if ok else '') + ': ' + why)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
