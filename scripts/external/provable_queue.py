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
"provable", "open bridge", "named bridge" or "bridge (" (case-insensitive; 31 such Props on 2026-12-18); a bridge counts as proved when some
`theorem`/`lemma` under runs/ has the type `NAME` or `<Namespace>.NAME` (the restated-verbatim convention: a later
file restates the def and proves it, so a theorem whose whole type is a def of the same name also counts).
A hit is a lead: read the docstring, prove the bridge (or its negation), and compose the closure without it.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DEF = re.compile(r'/--((?:(?!-/).)*?)-/\s*def\s+([A-Za-z_][A-Za-z0-9_\']*)\s*(?:\{[^}]*\}\s*)*:\s*Prop\s*:=', re.S)
PROV = re.compile(r'provable|open bridge|bridge \(|named bridge', re.I)
THM = re.compile(r'(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_\'.]*)\s*:\s*([A-Za-z_][A-Za-z0-9_\'.]*)\s*:=')


def lean_files():
    for d, _, fs in os.walk(os.path.join(ROOT, 'runs')):
        for f in fs:
            if f.endswith('.lean'):
                yield os.path.join(d, f)


def main():
    show_all = '--all' in sys.argv
    bridges = {}   # name -> (file, first docstring line)
    proved = {}    # last name component -> (theorem, file)
    for p in lean_files():
        try:
            src = open(p, encoding='utf-8').read()
        except OSError:
            continue
        for m in DEF.finditer(src):
            doc, name = m.group(1), m.group(2)
            if PROV.search(doc):
                bridges.setdefault(name, (os.path.relpath(p, ROOT), ' '.join(doc.split())[:140]))
        for m in THM.finditer(src):
            proved.setdefault(m.group(2).split('.')[-1], (m.group(1), os.path.relpath(p, ROOT)))
    open_n = 0
    for name in sorted(bridges):
        f, doc = bridges[name]
        if name in proved:
            if show_all:
                print(f'proved  {name}  ({f}) by {proved[name][0]} in {proved[name][1]}')
            continue
        open_n += 1
        print(f'OPEN    {name}  ({f}): {doc}')
    print(f'# {open_n} named bridge Props called provable and proved nowhere under runs/ '
          f'({len(bridges) - open_n} proved): prove them, then compose the closure without them')


if __name__ == '__main__':
    main()
