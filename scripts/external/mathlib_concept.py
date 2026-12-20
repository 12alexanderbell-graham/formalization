#!/usr/bin/env python3
"""Search Mathlib at a pin for a CONCEPT before writing "Mathlib lacks X" (run 2026-12-20T1427Z, annex LIV).

  python3 scripts/external/mathlib_concept.py [--pin DIR] WORD [WORD ...]
  e.g. python3 scripts/external/mathlib_concept.py torsion WeierstrassCurve
       python3 scripts/external/mathlib_concept.py Mordell
       python3 scripts/external/mathlib_concept.py --pin /home/claude/ext/pin finite torsion "Point"

Prints every Mathlib file (at the pin's Mathlib, default /home/claude/ext/pin) that contains ALL the words
(case-insensitive), and in it each declaration (theorem/lemma/def/instance/abbrev) whose name, statement line or
docstring contains the FIRST word, with its line number.

Why: run 2026-12-20T1227Z filed `TorsionFinite` (E(Q)_tors finite) as "in neither Mathlib at the pin nor OpenAI's
build" after searching OpenAI's .ilean files for `IsOfFinAddOrder` next to `WeierstrassCurve.Affine.Point`, and run
2026-12-20T1427Z spent about an hour proving it. Mathlib at the pin states it as
`WeierstrassCurve.Affine.finite_torsion : Finite (AddCommGroup.torsion W.Point)` in
`Mathlib/NumberTheory/Height/EllipticCurve.lean` (not under AlgebraicGeometry/EllipticCurve, and with
`AddCommGroup.torsion`, not `IsOfFinAddOrder`), next to the approximate parallelogram law that reduces Mordell-Weil
to weak Mordell-Weil. A shape search misses a theorem stated in another shape or directory; a concept search over
the words of the claim (here: torsion + WeierstrassCurve) finds it in one second.
"""
import os
import re
import sys

args = sys.argv[1:]
pin = "/home/claude/ext/pin"
if args[:1] == ["--pin"]:
    pin, args = args[1], args[2:]
if not args:
    print(__doc__)
    sys.exit(2)
root = os.path.join(pin, ".lake/packages/mathlib/Mathlib")
if not os.path.isdir(root):
    print(f"no Mathlib at {root}: make the pin with scripts/external/pin_env.sh")
    sys.exit(2)
words = [w.lower() for w in args]
decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(theorem|lemma|def|instance|abbrev|structure|class)\b(.*)")
hits = 0
for dp, _, fs in os.walk(root):
    for f in sorted(fs):
        if not f.endswith(".lean"):
            continue
        p = os.path.join(dp, f)
        try:
            text = open(p, encoding="utf-8").read()
        except OSError:
            continue
        low = text.lower()
        if not all(w in low for w in words):
            continue
        hits += 1
        rel = os.path.relpath(p, os.path.dirname(root))
        print(f"== {rel}")
        lines = text.split("\n")
        for i, line in enumerate(lines):
            m = decl.match(line)
            if not m:
                continue
            doc = " ".join(lines[max(0, i - 4):i]).lower()
            if words[0] in line.lower() or (words[0] in doc and "-/" in doc):
                print(f"  {i + 1}: {line.strip()[:160]}")
print(f"# {hits} Mathlib files contain all of: {' '.join(args)}")
