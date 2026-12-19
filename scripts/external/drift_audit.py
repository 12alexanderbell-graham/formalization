#!/usr/bin/env python3
"""Pin-drift audit: is every reading of every target-O row measured at its line's pin, with every direct difference
classified? (run 2026-12-19T1627Z, annex LIV)

  python3 scripts/external/drift_audit.py            # summary + every row with an open drift item
  python3 scripts/external/drift_audit.py --lines    # also one line per (manifest line, Readings module)
  python3 scripts/external/drift_audit.py --dispatch # print the drift.yml `only` input for every reading lacking a report

Why: readers write and compile readings against THIS repository's Mathlib; the binding replay elaborates the same
text at the outside pin. A Mathlib name that means something WEAKER at the pin lets a closure pass for a reading its
reader did not mean (O45 reader C: `IsMulTorsionFree`, EXTERNAL_BLOCKERS). `pin_drift.sh` / `drift.yml` measure this
(run 2026-12-02T0028Z), but nothing made the measurement a condition of DONE: the sweeps were dispatched by hand and
stopped on 2026-12-03 (last: Readings.radial, selfsimilar, qacparity), while readings kept being added. On
2026-12-19, 207 readings files were on the OpenAI lines of the manifest and 64 of them had never been measured; 25
DONE rows had a reading never measured or with an unclassified name. This script makes it mechanical.

Sources:
  reports         runs/*/drift/**/*.md except CLASSIFICATION.md (`pin_drift.sh` output). Newest run folder wins per
                  (readings path, outside revision). Reports before run 2026-12-19T1627Z carry no revision line; they
                  were made against the first OpenAI manifest line's revision (3344da5) and count only for lines at
                  that revision. A report with a `Readings blob:` line counts only while the file still has that blob.
  classifications every `| family | definitions | classification | reason |` table of runs/*/drift/CLASSIFICATION.md.
                  A definition name is classified by name, for every family (a name that changed meaning at the pin
                  changed it for every reading that uses it). `changed` beats `kept`, `kept` beats `kept (presumed)`, which is counted
                  as classified but listed separately (not verified mechanically). A row whose first cell is a
                  readings FILE (`runs/.../X.lean`) classified `pin-native` marks a file written and compiled at the
                  outside pin (it does not build under this repository's Mathlib, so pin_drift.sh cannot measure it,
                  and its readers' meaning is the pin's): OK without a report.

Per (line, Readings module): OK | NO REPORT | STALE (blob changed) | UNCLASSIFIED <names> | CHANGED <names>.
A row (validation/EXTERNAL_O.md, matched to lines as done_audit.py does) has a drift item open when any of its lines'
readings is not OK. A CHANGED name is settled for a row only when validation/ADJUDICATED.txt has a line for that row
whose reason mentions the name (the O45 pattern: the reading is restated with its reader's meaning and closed).
Rule (PROMPT note of run 2026-12-19T1627Z): a row is not DONE while this script lists it under DONE ROWS WITH OPEN
DRIFT; run drift.yml for the missing reports (`--dispatch`), classify every new direct name in the run's
`runs/<run>/drift/CLASSIFICATION.md`, and re-check the closures of a CHANGED name at the pin.
"""
import argparse, glob, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OLD_REV = '3344da59991ed94f9ba711217b29c1d760badfa6'
sys.path.insert(0, os.path.join(ROOT, 'scripts', 'external'))


def manifest():
    """{line: (rev, [(mod, path)])} for OpenAI lines with readings (the `_pin.lean` copy measured by its sibling)."""
    out = {}
    for l in open(os.path.join(ROOT, 'validation/external_replays.txt'), encoding='utf-8'):
        if l.startswith('#') or 'openai/math.git' not in l:
            continue
        f = l.rstrip('\n').split(' | ')
        toks = []
        for tok in f[-1].split():
            if tok.startswith('Readings.') and '=' in tok:
                mod, path = tok.split('=', 1)
                if path.endswith('_pin.lean') and os.path.exists(os.path.join(ROOT, path[:-len('_pin.lean')] + '.lean')):
                    path = path[:-len('_pin.lean')] + '.lean'
                toks.append((mod, path))
        if toks:
            out[f[0].strip()] = (f[2].strip(), toks)
    return out


def reports():
    """{(path, rev): (run folder, report file, blob or None, [direct names])}, newest run folder first."""
    out = {}
    files = [p for p in glob.glob(os.path.join(ROOT, 'runs/*/drift/**/*.md'), recursive=True)
             if os.path.basename(p) != 'CLASSIFICATION.md']
    for p in sorted(files):  # runs/<YYYY-MM-DDTHHMMZ>/...: lexical order is time order; later overwrites earlier
        txt = open(p, encoding='utf-8').read()
        m = re.match(r'# Pin drift: (\S+) \((\S+)\)', txt)
        if not m:
            continue
        path = m.group(2)
        b = re.search(r'^Readings blob: ([0-9a-f]+)\. Outside revision: (\S+)\.', txt, re.M)
        blob, rev = (b.group(1), b.group(2)) if b else (None, OLD_REV)
        sec = txt.split('Direct differences', 1)[1].split('Depth 2', 1)[0] if 'Direct differences' in txt else ''
        names = re.findall(r'^- `([^`]+)`', sec, re.M)
        out[(path, rev)] = (os.path.relpath(p, ROOT).split('/')[1], os.path.relpath(p, ROOT), blob, names)
    return out


def classifications():
    """{name: (class, file)}; class in changed | kept | presumed."""
    out = {}
    rank = {'presumed': 0, 'kept': 1, 'changed': 2, 'pin-native': 3}  # a verified `kept` settles a name another table only presumed
    for p in sorted(glob.glob(os.path.join(ROOT, 'runs/*/drift/CLASSIFICATION.md'))):
        for l in open(p, encoding='utf-8'):
            if not l.startswith('| ') or l.startswith('|---'):
                continue
            c = [x.strip() for x in re.split(r'(?<!\\)\|', l.strip().strip('|'))]  # `\|` inside a cell is not a column
            if len(c) == 3:  # `| definition | classification | reason |` (the 2026-12-02 summary table)
                defs, cls = c[0], c[1].lower()
            elif len(c) >= 4:  # `| family (report) | definition | classification | reason |`
                defs, cls = c[1], c[2].lower()
            else:
                continue
            if 'pin-native' in cls:  # a readings FILE written and compiled at the outside pin: nothing can drift
                k = 'pin-native'
            elif 'changed' in cls:
                k = 'changed'
            elif 'presumed' in cls:
                k = 'presumed'
            elif 'kept' in cls:
                k = 'kept'
            else:
                continue
            for n in re.findall(r'`([^`]+)`', defs):
                if n not in out or rank[k] > rank[out[n][0]]:
                    out[n] = (k, os.path.relpath(p, ROOT))
    return out


def blob(path):
    try:
        return subprocess.run(['git', 'hash-object', os.path.join(ROOT, path)], capture_output=True, text=True,
                              check=True).stdout.strip()
    except Exception:
        return None


def adjudicated():
    out = {}
    p = os.path.join(ROOT, 'validation/ADJUDICATED.txt')
    if os.path.exists(p):
        for l in open(p, encoding='utf-8'):
            if l.startswith('#') or not l.strip():
                continue
            f = [x.strip() for x in l.split('|')]
            out.setdefault(f[0], []).append(l)
    return out


def row_lines():
    """{row: (verdict head, [lines])}, matched as done_audit.py matches them."""
    import done_audit as da
    by_chal, _ = da.read_manifest(os.path.join(ROOT, 'validation/external_replays.txt'))
    rowmap = da.read_row_claims(os.path.join(ROOT, 'validation/ROW_CLAIMS.txt'))
    src = open(os.path.join(ROOT, 'validation/EXTERNAL_O.md'), encoding='utf-8').read().splitlines()
    names = {}
    for row in src:
        m = re.match(r'^\| (O\d+)[ |]', row)
        if m:
            names.setdefault(m.group(1), set()).update(
                re.findall(r'`([A-Za-z0-9_]+)`', row.split(' | ')[1] if ' | ' in row else ''))
    out = {}
    for row in src:
        if not re.match(r'^\| O\d+ \|', row):
            continue
        f = row.split(' | ')
        rid, fam, verdict = f[0].strip('| '), f[1], f[2]
        if 'DONE' not in verdict:
            continue
        chals = [c for c in names.get(rid, set()) | set(re.findall(r'`([A-Za-z0-9_]+)`', fam)) if c in by_chal]
        extra = rowmap.get(rid, ([], None))[0]
        lines = sorted({ln for c in chals for ln in by_chal[c]} | set(extra))
        out[rid] = (verdict.startswith('**DONE'), lines)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lines', action='store_true')
    ap.add_argument('--dispatch', action='store_true')
    a = ap.parse_args()
    man, rep, cls, adj = manifest(), reports(), classifications(), adjudicated()
    blobs = {}
    status = {}  # (line, mod) -> (state, detail)
    presumed = set()
    for ln, (rev, toks) in man.items():
        for mod, path in toks:
            r = rep.get((path, rev))
            if cls.get(path, ('',))[0] == 'pin-native':
                status[(ln, mod)] = ('OK', 'pin-native: ' + cls[path][1])
                continue
            if r is None:
                status[(ln, mod)] = ('NO REPORT', path)
                continue
            if r[2] is not None:
                if path not in blobs:
                    blobs[path] = blob(path)
                if blobs[path] != r[2]:
                    status[(ln, mod)] = ('STALE', f'{path}: report {r[1]} measured blob {r[2][:9]}')
                    continue
            ch = [n for n in r[3] if cls.get(n, ('',))[0] == 'changed']
            un = [n for n in r[3] if n not in cls]
            presumed.update(n for n in r[3] if cls.get(n, ('',))[0] == 'presumed')
            if ch:
                status[(ln, mod)] = ('CHANGED', ' '.join(ch) + f' ({r[1]})')
            elif un:
                status[(ln, mod)] = ('UNCLASSIFIED', ' '.join(un) + f' ({r[1]})')
            else:
                status[(ln, mod)] = ('OK', r[1])
    from collections import Counter
    cnt = Counter(s for s, _ in status.values())
    mods = {(m, p) for _, (_, t) in man.items() for m, p in t}
    print(f'drift: {len(status)} (line, readings) pairs over {len(man)} OpenAI lines, {len(mods)} readings files: '
          + ', '.join(f'{k} {v}' for k, v in sorted(cnt.items())))
    allun = sorted({n for s, d in status.values() if s == 'UNCLASSIFIED' for n in d.split(' (')[0].split()})
    if allun:
        print(f'unclassified direct names ({len(allun)}): ' + ' '.join(allun))
    if presumed:
        print(f'classified "kept (presumed)", not verified mechanically ({len(presumed)}): ' + ' '.join(sorted(presumed)))
    if a.lines:
        for (ln, mod), (s, d) in sorted(status.items()):
            print(f'  {ln} {mod}: {s} {d}')
    if a.dispatch:
        need = sorted({mod for (ln, mod), (s, _) in status.items() if s in ('NO REPORT', 'STALE')})
        print('drift.yml only=' + ' '.join(need))
    rows = row_lines()
    done_open, notdone_open = [], []
    for rid, (done, lines) in sorted(rows.items(), key=lambda kv: int(kv[0][1:])):
        items = []
        for ln in lines:
            for (l2, mod), (s, d) in status.items():
                if l2 != ln or s == 'OK':
                    continue
                if s == 'CHANGED' and any(n in ''.join(adj.get(rid, [])) for n in d.split(' (')[0].split()):
                    continue
                items.append(f'{ln}:{mod} {s}')
        if items:
            (done_open if done else notdone_open).append(f'{rid}: ' + '; '.join(sorted(set(items))))
    print(f'DONE ROWS WITH OPEN DRIFT: {len(done_open)}')
    for x in done_open:
        print('  ' + x)
    print(f'NOT DONE rows with open drift: {len(notdone_open)} (measure before writing them DONE)')


if __name__ == '__main__':
    main()
