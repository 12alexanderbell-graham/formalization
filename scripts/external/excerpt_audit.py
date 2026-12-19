#!/usr/bin/env python3
"""Excerpt audit: has `excerpt_gap.py` run for every DONE row of target O? (run 2026-12-19T1827Z, annex LIV)

  python3 scripts/external/excerpt_audit.py            # summary + DONE rows whose excerpt check has not run
  python3 scripts/external/excerpt_audit.py --all      # one line per row (DONE and NOT DONE)

Why: the coverage policy of run 2026-12-16T0827Z (validation/EXTERNAL_CONCLUSIONS.md) says the claims a DONE must
cover include "every numbered statement of its introduction (what `excerpt_gap.py` lists)". Blind readers read an
EXCERPT of the manuscript (`sources/*.tex`, mostly `introduction_lines1-N.tex`), chosen by the brief's writer; on
O85 the excerpt stopped before the manuscript's Theorem 1.2 and the DONE row said nothing. The one excerpt sweep
(run 2026-12-09T2228Z, `runs/2026-12-09T2228Z/excerpt_gap/`) covered the 45 families that were DONE that day; rows
promoted to DONE later were never swept, and nothing printed them. Run 2026-12-18T0427Z held O69 NOT DONE for exactly
this missing check while 64 other DONE rows lacked it too (this script, 2026-12-19). The check needs the manuscript
source (openai/math), which this session does not read pending Alexander's answer (STATE, open question 1), so this
script cannot run the check; it makes the missing check visible, every run, through start_run.sh.

Sources:
  checked families  first column of every runs/*/excerpt_gap/families.tsv that has a gaps.txt next to it (the sweep
                    output; a family listed there was compared with its whole introduction).
  rows, lines       validation/EXTERNAL_O.md rows matched to manifest lines as done_audit.py matches them.
  excerpt files     sources/*.tex beside every Readings file of the row's lines (runs/<run>/O/<family>/sources).

Per row: CHECKED (excerpt_gap ran for it; the row must record what gaps.txt lists for it) | NOT RUN (no sweep; the
excerpt files are listed, so the check can be run as soon as the manuscripts can be read) | NO SOURCES (no excerpt
file found beside the readings).
"""
import argparse, glob, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 'scripts', 'external'))


def checked_families():
    out = {}
    for tsv in glob.glob(os.path.join(ROOT, 'runs', '*', 'excerpt_gap', 'families.tsv')):
        if not os.path.exists(os.path.join(os.path.dirname(tsv), 'gaps.txt')):
            continue
        run = tsv.split(os.sep)[-3]
        for l in open(tsv, encoding='utf-8'):
            if l.strip() and not l.startswith('#'):
                out.setdefault(l.split('\t')[0].strip(), run)
    return out


def readings_paths():
    """{line: [readings file paths]} for every manifest line."""
    out = {}
    for l in open(os.path.join(ROOT, 'validation/external_replays.txt'), encoding='utf-8'):
        if l.startswith('#') or not l.strip():
            continue
        f = [x.strip() for x in l.rstrip('\n').split('|')]
        if len(f) < 8:
            continue
        out[f[0]] = [tok.split('=', 1)[1] for tok in f[7].split() if tok.startswith('Readings.') and '=' in tok]
    return out


def sources_for(paths):
    found = set()
    for p in paths:
        d = os.path.dirname(os.path.join(ROOT, p))
        for _ in range(3):  # runs/<run>/O/<family>/closure/Readings.lean: sources/ sits beside closure/
            cand = os.path.join(d, 'sources')
            if os.path.isdir(cand):
                found.update(os.path.relpath(x, ROOT) for x in glob.glob(os.path.join(cand, '*.tex')))
                break
            d = os.path.dirname(d)
    return sorted(found)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--all', action='store_true')
    a = ap.parse_args()
    from drift_audit import row_lines
    rows = row_lines()
    chk = checked_families()
    rp = readings_paths()
    res = {}
    for rid, (done, lines) in rows.items():
        srcs = sources_for([p for ln in lines for p in rp.get(ln, [])])
        if rid in chk:
            st = f'CHECKED ({chk[rid]})'
        elif srcs:
            st = 'NOT RUN'
        else:
            st = 'NO SOURCES'
        res[rid] = (done, st, srcs)
    key = lambda r: int(r[1:])
    done_rows = [r for r in res if res[r][0]]
    notrun = [r for r in sorted(done_rows, key=key) if not res[r][1].startswith('CHECKED')]
    print(f'excerpt check (excerpt_gap.py): {len(res)} rows, {len(done_rows)} DONE; DONE and checked '
          f'{len(done_rows) - len(notrun)}; DONE ROWS WITH THE EXCERPT CHECK NOT RUN: {len(notrun)}')
    if notrun:
        print('  ' + ' '.join(notrun))
        print('  (coverage policy, EXTERNAL_CONCLUSIONS: a DONE covers every numbered statement of the introduction; '
              'these rows were never compared with the whole introduction. Needs the manuscripts: STATE open question 1.)')
    for r in sorted(res, key=key):
        done, st, srcs = res[r]
        if a.all or (done and not st.startswith('CHECKED')):
            if a.all:
                print(f'{r}\t{"DONE" if done else "NOT DONE"}\t{st}\t{" ".join(srcs)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
