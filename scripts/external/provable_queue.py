#!/usr/bin/env python3
"""Named bridge Props that a closure file calls provable but no Lean file under runs/ proves: a work queue.

  python3 scripts/external/provable_queue.py            # one line per open provable bridge, then a count
  python3 scripts/external/provable_queue.py --all      # also list the bridges already proved, with the proof

Why (run 2026-12-18T1827Z, annex LIV): O150's reader C closures (runs 2026-12-03T2228Z, 2026-12-04T2228Z) rested on
five named Props whose docstrings said "Provable" or "provable, not done in the time box" (`C_FormBridge`,
`FrozenFormBounded`, `TFBounded`, `C_GroundToFrozen`, `C_RadiusBridge`). Nothing listed them as work, so the row sat
NOT DONE "on named model-identification bridges" for two weeks; this run proved all five in about 70 minutes
(`runs/2026-12-18T1827Z/O/ionization/`). The queues printed by start_run.sh read EXTERNAL_O.md's prose; this one
reads the Lean, where the bridges are defined.

How: every `def NAME : Prop` in a `.lean` file under runs/ whose doc comment (the `/-- ... -/` just before it) says
"provable", "open bridge", "missing bridge", "named bridge" or "bridge (" (case-insensitive); a bridge counts as proved when some
`theorem`/`lemma` under runs/ has the type `NAME` or `<Namespace>.NAME` (the restated-verbatim convention: a later
file restates the def and proves it, so a theorem whose whole type is a def of the same name also counts).
Bridges whose closure directory is named only by rows already DONE are dropped as moot (shown with --all).
A hit is a lead: read the docstring, prove the bridge (or its negation), and compose the closure without it.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEF = re.compile(r'/--((?:(?!-/).)*?)-/\s*def\s+([A-Za-z_][A-Za-z0-9_\']*)\s*(?:\{[^}]*\}\s*)*:\s*Prop\s*:=', re.S)
PROV = re.compile(r'provable|open bridge|missing bridge|bridge \(|named bridge', re.I)
THM = re.compile(r'(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\'.]*)\s*:\s*([A-Za-z_][A-Za-z0-9_\'.]*)\s*:=')
# Run 2026-12-23T1027Z (annex LIV): a bridge proved with its definition UNFOLDED in the theorem's type
# (`theorem mordellWeilQuot_proved : ∀ (a b : ℤ) …, Module.Finite … :=`, runs/2026-12-20T1627Z/O/bsd/mw/WeakMWProof.lean)
# was listed OPEN for three days (MordellWeilQuot, row O176), because THM matches only `theorem X : Name :=`.
# Also count a binder-free theorem whose whole type is, up to whitespace, the bridge's definition body.
THMBODY = re.compile(r'(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\'.]*)\s*:\s*(.*?)\s*:=', re.S)
BODYEND = re.compile(r'\n\s*\n|\n(?=(?:theorem|lemma|def|abbrev|noncomputable|/--|end |namespace|section|open|variable|#))')


def norm(t):
    return ' '.join(t.split())


def lean_files():
    for d, _, fs in os.walk(os.path.join(ROOT, 'runs')):
        for f in fs:
            if f.endswith('.lean'):
                yield os.path.join(d, f)


def row_status():
    """directory of a closure file -> verdicts of the EXTERNAL_O.md rows whose text names that directory"""
    rows = []
    path = os.path.join(ROOT, 'validation', 'EXTERNAL_O.md')
    for line in open(path, encoding='utf-8'):
        m = re.match(r'\| (O\d+) ', line)
        if m:
            cols = line.split('|')
            rows.append((m.group(1), cols[3].strip() if len(cols) > 3 else '', line))
    return rows


def rows_for(f, rows):
    d = os.path.dirname(f)
    while d.count('/') > 3 and not any(d in r[2] for r in rows):
        d = os.path.dirname(d)
    return [(o, 'DONE' if v.startswith('**DONE') else 'NOT DONE') for o, v, line in rows if d in line]


def main():
    show_all = '--all' in sys.argv
    rows = row_status()
    bridges = {}   # name -> (file, first docstring line)
    proved = {}    # last name component -> (theorem, file)
    bodies = {}    # name -> normalised definition body
    thm_types = {}  # normalised theorem type -> (theorem, file)
    for p in lean_files():
        try:
            src = open(p, encoding='utf-8').read()
        except OSError:
            continue
        for m in DEF.finditer(src):
            doc, name = m.group(1), m.group(2)
            if PROV.search(doc):
                bridges.setdefault(name, (os.path.relpath(p, ROOT), ' '.join(doc.split())[:140]))
                rest = src[m.end():]
                e = BODYEND.search(rest)
                bodies.setdefault(name, norm(rest[:e.start()] if e else rest))
        for m in THMBODY.finditer(src):
            thm_types.setdefault(norm(m.group(2)), (m.group(1), os.path.relpath(p, ROOT)))
        for m in THM.finditer(src):
            proved.setdefault(m.group(2).split('.')[-1], (m.group(1), os.path.relpath(p, ROOT)))
    open_n = 0
    for name in sorted(bridges):
        f, doc = bridges[name]
        if name not in proved and bodies.get(name) and bodies[name] in thm_types:
            proved[name] = thm_types[bodies[name]]
        if name in proved:
            if show_all:
                print(f'proved  {name}  ({f}) by {proved[name][0]} in {proved[name][1]}')
            continue
        rs = rows_for(f, rows)
        if rs and all(st == 'DONE' for _, st in rs):
            if show_all:
                print(f'moot    {name}  ({f}): row(s) {", ".join(o for o, _ in rs)} DONE')
            continue
        open_n += 1
        tag = ', '.join(f'{o} {st}' for o, st in rs) or 'row not found'
        print(f'OPEN    {name}  [{tag}]  ({f}): {doc}')
    print(f'# {open_n} named bridge Props called provable or open, proved nowhere under runs/, on rows not DONE '
          f'({len(bridges) - open_n} proved or moot): prove them, then compose the closure without them')


if __name__ == '__main__':
    main()
