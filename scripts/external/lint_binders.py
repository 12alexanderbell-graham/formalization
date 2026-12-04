#!/usr/bin/env python3
"""Flag big-operator binders whose body silently swallows the rest of an expression (run 2026-12-03T2228Z, annex LIV).

  python3 scripts/external/lint_binders.py <file.lean> [...]        exit 1 if any hit

Why: in Lean 4 (Mathlib notation) the body of `∫ x, …`, `∫⁻ x, …`, `⨆ i, …`, `⨅ i, …` extends past `+` and `-`, so
    T * ∫ x, f x - Z * ∫ x, g x + c        parses as        T * ∫ x, (f x - Z * ∫ x, (g x + c))
Two of three blind readers of O150 (run 2026-12-03T2228Z, readers A and B, Opus and Sonnet) wrote the Thomas-Fermi
functional and the Coulomb energy this way; their energies became 0 or junk and five of their readings were false as
written (the closure proved it). Nobody saw it: the files compile, and the text reads like the paper.
How: a token-level scan. When a big operator opens at parenthesis depth d and, before the depth drops below d, a
binary `+` or `-` appears at depth d after the binder's comma, at the start of a line or followed on its line by
another big operator, the line is flagged (norm and absolute-value bars count as brackets; `∂` ends an integral's
body). Comments and strings are skipped. A hit is a lead to check, not a proof of a defect (a sum whose body
really is `f i - g i` is written on one line or in parentheses to silence it).
"""
import re
import sys

# `∑`/`∏` parse their body at precedence 67, above `+`/`-` (65), so `∑ i, f i + c` is `(∑ i, f i) + c`; `∫`, `∫⁻`,
# `⨆`, `⨅` parse it at 60, below `+`/`-`, so they swallow the rest. Relations (`=`, `≤`, `<`, ...) end the body.
OPS = ('∫', '⨆', '⨅')
RELS = ('=', '≤', '<', '≥', '>', '≠', '↔', '∧', '∨', '→')


def strip_comments(src):
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            j = len(src) if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        out.append(src[i]); i += 1
    return ''.join(out)


def scan(path):
    src = strip_comments(open(path, encoding='utf-8').read())
    hits = []
    depth = 0
    open_binders = []  # (depth, line, after_comma)
    bars = []
    line = 1
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c == '\n':
            line += 1
            # a new top-level declaration closes everything
            rest = src[i + 1:i + 40]
            if re.match(r'(theorem|lemma|def|noncomputable|structure|abbrev|instance|end|namespace|section|variable|open)\b', rest):
                open_binders = []
                depth = 0
                bars = []
            i += 1; continue
        if c in '‖|':
            if bars and bars[-1] == (c, depth - 1):
                bars.pop(); depth -= 1
                open_binders = [b for b in open_binders if b[0] <= depth]
            else:
                bars.append((c, depth)); depth += 1
            i += 1; continue
        if c in RELS and not src.startswith(':=', i - 1) and not src.startswith('=>', i):
            open_binders = [b for b in open_binders if b[0] < depth]
        if c == '∂':
            open_binders = [b for b in open_binders if b[0] < depth]
        if c in '([{⟨':
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
            open_binders = [b for b in open_binders if b[0] <= depth]
        elif c == ',':
            open_binders = [(d, l, True) if d == depth else (d, l, a) for (d, l, a) in open_binders]
        elif any(src.startswith(op, i) for op in OPS) and (i + 1 < n):
            # binder only if followed by an identifier/pattern and a comma before the next ':=' at this depth
            open_binders.append((depth, line, False))
        elif c in '+-' and open_binders:
            prev = src[i - 1] if i else ' '
            nxt = src[i + 1] if i + 1 < n else ' '
            ls = src.rfind('\n', 0, i) + 1
            le = src.find('\n', i); le = n if le < 0 else le
            at_start = src[ls:i].strip() == ''
            more_binder = any(op in src[i:le] for op in OPS)
            if prev == ' ' and nxt == ' ' and (at_start or more_binder):
                for (d, l, a) in open_binders:
                    if d == depth and a:
                        hits.append((line, l))
                        break
        elif c == ':' and src.startswith(':=', i):
            open_binders = [b for b in open_binders if b[0] < depth]
        i += 1
    return hits


def main():
    bad = 0
    for p in sys.argv[1:]:
        seen = set()
        for (ln, bl) in scan(p):
            if ln in seen:
                continue
            seen.add(ln)
            bad += 1
            print(f'{p}:{ln}: binary +/- inside the body of the big-operator binder opened on line {bl} '
                  f'(the body extends right; parenthesize the binder if the operator is meant outside)')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
