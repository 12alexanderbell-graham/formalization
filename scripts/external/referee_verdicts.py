#!/usr/bin/env python3
"""Per-claim referee verdicts of target-O families, so a run never plans the closure of a reading claim that its
referee judged FALSE AS STATED or DEFECT (run 2026-12-24T1227Z, annex LIV).

    python3 scripts/external/referee_verdicts.py [--all] [FAMILY ...]     e.g. ffbsd tate
    python3 scripts/external/referee_verdicts.py --selftest

Why: run 2026-12-24T1027Z's STATE step 2 planned "reader B's rank and leading claims from order_and_leading"; run
2026-12-23T0827Z's referee had judged reader B's leading claim FALSE AS STATED (its NeronTateData does not pin the
pairing's scale, `referee/test_B_rescale.lean`). The verdict lived only in a REFEREE.md that the next-step writer did
not reopen, so run 1227Z read the reading, found the reader's own comment saying so, and lost the planning time.
How: every `runs/*/O/<family>/**/REFEREE.md` line of the form `<Reader> <claim>: <VERDICT>` (the summary block the
referee briefs ask for) is printed with its file; without --all only verdicts other than FAITHFUL are printed. A family
is the directory right under `O/`. The newest referee file per (family, reader, claim) wins and older ones are shown
as superseded.
"""
import glob, os, re, sys

LINE = re.compile(r'^\**\s*([A-Z])\s+([A-Za-z][\w-]*)\s*:\s*(FAITHFUL|FALSE AS STATED|DEFECT[^*]*|CORRECT|WRONG[^*]*)\**\s*$')


def scan(root='.'):
    out = {}
    for f in sorted(glob.glob(os.path.join(root, 'runs/*/O/**/REFEREE.md'), recursive=True)):
        parts = f.split(os.sep)
        try:
            fam = parts[parts.index('O') + 1]
        except (ValueError, IndexError):
            continue
        run = parts[parts.index('runs') + 1]
        with open(f, encoding='utf-8', errors='replace') as h:
            for line in h:
                m = LINE.match(line.strip())
                if m:
                    key = (fam, m.group(1), m.group(2).lower())
                    out.setdefault(key, []).append((run, m.group(3).strip(), f))
    return out


def report(out, fams, show_all):
    n = 0
    for (fam, reader, claim), hist in sorted(out.items()):
        if fams and fam not in fams:
            continue
        hist = sorted(set(hist))
        run, verdict, f = hist[-1]
        if show_all or verdict != 'FAITHFUL':
            older = '; superseded: ' + ', '.join(f'{r} {v}' for r, v, _ in hist[:-1]) if len(hist) > 1 else ''
            print(f'{fam} reader {reader} {claim}: {verdict}  ({f}){older}')
            n += 1
    return n


def selftest():
    import tempfile
    d = tempfile.mkdtemp()
    p = os.path.join(d, 'runs/2026-01-01T0000Z/O/fam/referee')
    os.makedirs(p)
    with open(os.path.join(p, 'REFEREE.md'), 'w') as h:
        h.write('A rank: FAITHFUL\nB leading: FALSE AS STATED\n**C sha: DEFECT (Translation)**\nnot a verdict: x\n')
    out = scan(d)
    assert out[('fam', 'B', 'leading')][0][1] == 'FALSE AS STATED', out
    assert out[('fam', 'C', 'sha')][0][1] == 'DEFECT (Translation)', out
    assert ('fam', 'A', 'rank') in out and len(out) == 3, out
    print('selftest OK')


if __name__ == '__main__':
    args = sys.argv[1:]
    if '--selftest' in args:
        selftest(); sys.exit(0)
    show_all = '--all' in args
    fams = [a for a in args if not a.startswith('--')]
    n = report(scan(), fams, show_all)
    print(f'# {n} claim verdicts' + ('' if show_all else ' other than FAITHFUL') + (f' in {", ".join(fams)}' if fams else ''))
