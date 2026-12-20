#!/usr/bin/env python3
"""List target-O verdict rows whose only stated wait is a replay that has since finished (run 2026-12-04T2228Z,
annex LIV).

  python3 scripts/external/stale_verdicts.py [--status validation/EXTERNAL_REPLAY_STATUS.md] [--table validation/EXTERNAL_O.md]

Why: the verdict column of validation/EXTERNAL_O.md is written by hand when a run reads a finished replay. Rows
are written as "NOT DONE (statement DONE: 7/7; replay PASSED ...; leanchecker pending)" and the run that wrote
them moves on; replay_status.py (run 2026-12-02T0028Z) made the CI record readable, but nothing compared it with
the verdict rows. On 2026-12-04 at 23:40Z, rows such as O2 (Catalan, line O-catalan PASSED with leanchecker 4/4
since 2026-11-27) still read NOT DONE "leanchecker pending": the DONE count reported to Alexander understated
the system's checked results by every such row, and a FAILED line behind a "replay dispatched" row was not
re-dispatched.
How: a row is matched to its manifest lines by the challenge names in backticks in its family column
(manifest field 6, `ComparatorChallenges.<name>`). Reported:
  CANDIDATE DONE  the verdict says the statement is complete ("statement DONE", "DONE pending", or "k/k")
                  and every matched line is PASSED (replay, axioms, nanoda, leanchecker 4/4); the lock
                  holder re-reads the row and writes DONE (statement level) if nothing else is open.
  WAITING ON CI   statement complete, some matched line RUNNING/NONE: nothing to do but read later.
  RE-DISPATCH     statement complete or replay mentioned, some matched line FAILED or PARTIAL.
  STALE WAIT TEXT (run 2026-12-19T0827Z) the row's current text (before "Earlier:") says leanchecker running/pending
                  or replay pending/dispatched while every matched line is PASSED: correct the row (it may be listed
                  under another heading too).
  CLOSURE QUEUE   (run 2026-12-10T0828Z, annex LIV) NOT DONE, statement not complete, and every matched line
                  PASSED: the proof side is finished and only statement-level items are open (readings not
                  closed, or claims with no Lean statement). These are the next closure rounds (PROMPT working
                  note "a corollary ... is a closure to write"). Why: O44 and O47 sat NOT DONE from 2026-11-27 to
                  2026-12-10 with replays PASSED and one derivable corollary each open; no list pointed at them.
  SETTLED, DISCLOSED GAP ONLY   (run 2026-12-16T2227Z, annex LIV) closure-queue rows whose verdict opens with
                  "**NOT DONE: ... the remaining gap is the disclosed one**": every open claim is one the scope document
                  says is not formalized, so no closure can change them. Printed on one line, apart from the queue.
                  Why: seven such rows (O40, O107, O122, O137, O152, and O41/O67 before their rows said so) were
                  listed in CLOSURE QUEUE every run, so the actionable rows were mixed with final ones.
                  Run 2026-12-19T1027Z: only rows whose text records a derivation attempt ("derivation tried",
                  "not derivable", "does not follow from the frozen" or "... library") stay here; the others are listed as
  DISCLOSED GAP, DERIVATION NOT TRIED   a disclosure says the release's Lean does not STATE a claim, not that the
                  claim cannot be derived from what it does state. Why: O41's Corollary 1.2 (m/2 <= chi_f <= chi) sat
                  here from 2026-12-16 as "no closure can change them"; it followed from the frozen alpha(G) <= 2 by
                  double counting and colour classes in about 40 minutes (`runs/2026-12-19T1027Z/O/hadwiger/`).
                  Try the derivation (frozen statement + library + elementary steps), then record its outcome in
                  the row with one of the phrases above.
A report, not a judge: the row's own text decides (a closed count k/k can coexist with an open coverage item).
Called by scripts/start_run.sh. Exit 0 always.
"""
import argparse
import os
import re


def read_status(path):
    st = {}
    for line in open(path, encoding='utf-8'):
        m = re.match(r'^\| ([A-Za-z0-9][^|]*?) \| (PASSED|RUNNING|PARTIAL|FAILED|NONE) \|', line)
        if m:
            st[m.group(1).strip()] = m.group(2)
    return st


def read_manifest(path):
    by_chal = {}
    for line in open(path, encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        f = [x.strip() for x in line.rstrip('\n').split('|')]
        if len(f) < 6:
            continue
        chal = f[5].split('.')[-1]
        by_chal.setdefault(chal, []).append(f[0])
    return by_chal


def complete(verdict):
    v = verdict[:400]
    if re.search(r'statement DONE|DONE pending', v):
        return True
    m = re.search(r'\((?:[^()]*?:\s*)?(\d+)/(\d+)\b', v)
    return bool(m and m.group(1) == m.group(2))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--status', default='validation/EXTERNAL_REPLAY_STATUS.md')
    ap.add_argument('--table', default='validation/EXTERNAL_O.md')
    ap.add_argument('--manifest', default='validation/external_replays.txt')
    a = ap.parse_args()
    if not all(os.path.exists(p) for p in (a.status, a.table, a.manifest)):
        print('stale_verdicts: input missing, skipped')
        return
    st, by_chal = read_status(a.status), read_manifest(a.manifest)
    # Run 2026-12-17T0627Z (annex LIV): lines whose closure the Lean kernel cannot check on the runner
    # (validation/kernel_heavy.txt) were listed under RE-DISPATCH and re-dispatched five times; list them apart.
    heavy = set()
    if os.path.exists('validation/kernel_heavy.txt'):
        for ln in open('validation/kernel_heavy.txt', encoding='utf-8'):
            if ln.strip() and not ln.startswith('#') and not ln.startswith('line |'):
                heavy.add(ln.split(' | ')[0].strip())
    out = {'CANDIDATE DONE': [], 'WAITING ON CI': [], 'RE-DISPATCH': [],
           'KERNEL MEMORY (do not re-dispatch; validation/kernel_heavy.txt)': [], 'CLOSURE QUEUE': [],
           'SETTLED, DISCLOSED GAP ONLY': [], 'DISCLOSED GAP, DERIVATION NOT TRIED': [], 'STALE WAIT TEXT': []}
    for line in open(a.table, encoding='utf-8'):
        if not re.match(r'^\| O\d+ \|', line):
            continue
        f = line.split(' | ')
        if len(f) < 3:
            continue
        row, fam, verdict = f[0].strip('| '), f[1], f[2]
        if verdict.startswith('**DONE**'):
            continue
        chals = [c for c in re.findall(r'`([A-Za-z0-9_]+)`', fam) if c in by_chal]
        lines = sorted({ln for c in chals for ln in by_chal[c]})
        if not lines:
            continue
        stats = {ln: st.get(ln, 'NONE') for ln in lines}
        detail = ', '.join(f'{ln} {s}' for ln, s in stats.items())
        # Run 2026-12-19T0827Z (annex LIV): a row's CURRENT text (before its first "Earlier:") can still say it waits
        # on CI long after every matched line PASSED: O1 said "leanchecker running; `QuasiRiemannHypothesis` replay
        # pending" from 2026-11-27 to 2026-12-19 (all three lines PASSED with leanchecker 4/4 on 2026-11-27), O112
        # "leanchecker pending" from 2026-12-02 to 2026-12-18. Such rows had other open items, so no list above named
        # them. Listed apart (a row may also be in another list): re-read the row and correct the wait text.
        cur = verdict.split('Earlier:')[0][:400]  # the head: older runs' text further on is history
        # Run 2026-12-19T1027Z: a row corrected by a dated note ("the replay wait written in this row is stale") keeps
        # its older wait words (history is never rewritten), so the note ends the listing; a later wait text written
        # after the note (a new dispatch) is listed again because it sits before the note in the head; the bold
        # verdict head itself (O89, O109, O110: "**NOT DONE, replay pending ...**") is covered by the note after it.
        if 'the replay wait written in this row is stale' in cur:
            cur = cur.split('the replay wait written in this row is stale')[0]
            cur = re.sub(r'^\*\*[^*]+\*\*', '', cur)
        if (verdict.startswith('**NOT DONE') and all(s == 'PASSED' for s in stats.values())
                and re.search(r'leanchecker (?:running|pending)|replays? (?:pending|dispatched)', cur)):
            out['STALE WAIT TEXT'].append((row, detail, verdict))
        if any(s in ('FAILED', 'PARTIAL') for s in stats.values()):
            if complete(verdict) or re.search(r'replay', verdict[:400]):
                bad = [ln for ln, s in stats.items() if s in ('FAILED', 'PARTIAL')]
                key = ('KERNEL MEMORY (do not re-dispatch; validation/kernel_heavy.txt)'
                       if bad and all(ln in heavy for ln in bad) else 'RE-DISPATCH')
                out[key].append((row, detail, verdict))
        elif complete(verdict):
            # Run 2026-12-20T1427Z (annex LIV): O27, written DONE on 2026-12-18, was still printed as CANDIDATE DONE
            # every run ("6/6" in its text); a row whose verdict already opens with DONE is not a candidate.
            if verdict.startswith('**DONE'):
                continue
            key = 'CANDIDATE DONE' if all(s == 'PASSED' for s in stats.values()) else 'WAITING ON CI'
            out[key].append((row, detail, verdict))
        elif verdict.startswith('**NOT DONE') and all(s == 'PASSED' for s in stats.values()):
            head = verdict[2:].split('**', 1)[0]  # the bold verdict phrase
            key = 'SETTLED, DISCLOSED GAP ONLY' if 'the remaining gap is the disclosed one' in head else 'CLOSURE QUEUE'
            if key == 'SETTLED, DISCLOSED GAP ONLY' and not re.search(
                    r'derivation tried|not derivable|does not follow from the (?:frozen|library)|attempt is recorded', line):
                key = 'DISCLOSED GAP, DERIVATION NOT TRIED'
            out[key].append((row, detail, verdict))
    for k, rows in out.items():
        print(f'{k}: {len(rows)}')
        if k in ('CLOSURE QUEUE', 'SETTLED, DISCLOSED GAP ONLY', 'DISCLOSED GAP, DERIVATION NOT TRIED'):
            print('  ' + ' '.join(r for r, _, _ in rows))
            continue
        for row, detail, verdict in rows:
            v = re.sub(r'\s+', ' ', verdict)[:140]
            print(f'  {row}: {detail} | {v}')


if __name__ == '__main__':
    main()
