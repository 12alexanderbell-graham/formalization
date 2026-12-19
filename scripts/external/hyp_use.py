#!/usr/bin/env python3
"""Where does an outside library theorem USE each of its hypotheses? (run 2026-12-19T0227Z, annex LIV)

    PIN=<pin> ART=<build> scripts/external/lib_probe.sh '<Mod>' -p '<Theorem>' > probe.txt
    python3 scripts/external/hyp_use.py probe.txt '<Theorem>'          # every binder, its uses in the proof term
    python3 scripts/external/hyp_use.py --control                         # planted term: must report one use of hs

Why: OpenAI's `cyclic_shear_obstruction` (O143) assumes that every two points of the space lie on a
bi-infinite line parametrized linearly, which a general proper CAT(0) space does not satisfy, so the
manuscript's CAT(0) corollaries looked out of reach of the library (filed as disclosed gaps on
2026-12-03). The proof term used that hypothesis exactly once, to feed `exists_minimizing_axis` a line
through one point of a minset and its image; that one fact is provable from geodesic segments alone
(Bridson-Haefliger II.6.8), and with it the whole library argument ran on every proper CAT(0) space
(`runs/2026-12-19T0227Z/O/conjpoints/Cat0Axis.lean`). Before calling a library theorem's hypothesis
too strong for a reading, list where the proof uses it: often only one lemma call needs it, and that
call can be replaced.

How: reads `#print` output (lib_probe.sh -p), takes the binders of the outermost `fun ... =>` of the
named theorem's value, and prints for each binder the number of uses in the body and, for each use,
the innermost library constant applied around it (the last `OAI.`/capitalized dotted name before the
use on the same or the previous lines) with a short excerpt. Binders never used are reported as
UNUSED (an unused hypothesis is a free strengthening of the theorem).
"""
import re
import sys

CONTROL = """theorem Lib.thm : ∀ {X : Type} (C : Lib.S X), (∀ x y : X, Lib.P x y) → ∀ (f : X), Lib.Q f → False :=
fun {X} C hs f hf =>
  Exists.casesOn (Lib.axis C f (hs f f))
    fun u h => Lib.done C u hf
"""


def decl_block(text, name):
    lines = text.split('\n')
    start = None
    for i, l in enumerate(lines):
        if re.match(r'^(theorem|def|@\[[^\]]*\] def|noncomputable def|protected theorem|private theorem) '
                    + re.escape(name) + r'(\.\{|\s|$)', l):
            start = i
            break
    if start is None:
        return None
    end = len(lines)
    for j in range(start + 1, len(lines)):
        if re.match(r'^(theorem|def|@\[|noncomputable def|structure|inductive|protected |private )', lines[j]):
            end = j
            break
    return '\n'.join(lines[start:end])


def analyse(block):
    m = re.search(r'\n(fun\b.*?=>)', block, re.S)
    if not m:
        return None, []
    head = m.group(1)
    body = block[m.end():]
    binder_text = re.sub(r'\[[^\]]*\]', ' ', head[3:-2])  # instance binders `[MetricSpace X]` are not hypotheses
    names = re.findall(r'[{(]?\s*([^\s{}()\[\]:=]+)', binder_text)
    binders = [n for n in names if n not in ('fun',) and not n.startswith('inst')]
    out = []
    for b in binders:
        pat = re.compile(r'(?<![\w.\'])' + re.escape(b) + r'(?![\w\'])')
        uses = []
        for mm in pat.finditer(body):
            pre = body[max(0, mm.start() - 400):mm.start()]
            consts = re.findall(r'([A-Z][\w]*(?:\.[\w\']+)+)', pre)
            ctx = consts[-1] if consts else '?'
            excerpt = ' '.join(body[max(0, mm.start() - 60):mm.end() + 40].split())
            uses.append((ctx, excerpt))
        out.append((b, uses))
    return head, out


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--control':
        _, res = analyse(decl_block(CONTROL, 'Lib.thm'))
        d = {b: len(u) for b, u in res}
        ok = d.get('hs') == 1 and d.get('hf') == 1 and d.get('C') == 2
        print('control:', d, 'PASS' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
    if len(sys.argv) < 3:
        print(__doc__)
        sys.exit(2)
    text = open(sys.argv[1]).read()
    block = decl_block(text, sys.argv[2])
    if block is None:
        print('declaration not found:', sys.argv[2])
        sys.exit(2)
    head, res = analyse(block)
    if head is None:
        print('no `fun ... =>` value (an axiom, an opaque, or a term without binders)')
        sys.exit(2)
    print('binders:', ' '.join(b for b, _ in res))
    for b, uses in res:
        if not uses:
            print(f'{b}: UNUSED')
            continue
        print(f'{b}: {len(uses)} use(s)')
        for ctx, ex in uses[:8]:
            print(f'   in {ctx}:  …{ex}…')


if __name__ == '__main__':
    main()
