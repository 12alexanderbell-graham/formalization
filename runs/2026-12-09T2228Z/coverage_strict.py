#!/usr/bin/env python3
"""Stricter coverage of blind readings by closures (run 2026-12-09T2228Z, auditor; proposal for
scripts/external/coverage.py).

  python3 coverage_strict.py <reading.lean> <closure.lean> [...]          one line, like coverage.py
  python3 coverage_strict.py --manifest <validation/external_replays.txt>  every manifest line, differences only

Why: coverage.py counts a reading theorem X as "closed" when ANY closure file contains the text
`type_of% @X`: in a theorem that assumes an unproved bridge Prop, in a theorem that REFUTES the reading
(`¬ type_of% @X`), in a comment or in a docstring. Negative control `coverage_holes/` (four readings, none
closed): coverage.py prints 4/4 closed and exit 0, so replay.sh prints "coverage ... COMPLETE (a DONE needs
COMPLETE)".

Rule here: X is closed only by a `theorem`/`lemma` (comments and docstrings removed) with NO binders before
its top-level colon whose statement is
  type_of% @X                                   (EXACT), or
  (type_of% @F) → (type_of% @X)  /  ↔           (FROZEN⇒, F listed so a reader can check F is a frozen theorem),
or the old second route (statement names `Frozen.` and X, no binders: FROZEN-FORM, listed).
Anything else that mentions X is CONDITIONAL (binders: a hypothesis or argument), NEGATED, OTHER-SHAPE or
COMMENT-ONLY, and counts as not closed. Exit 1 if any reading theorem is not closed.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'scripts', 'external'))
import coverage as old  # noqa: E402  (reading-theorem extraction is kept exactly as it is)


def strip_comments(src):
    src = re.sub(r'/-.*?-/', ' ', src, flags=re.S)  # docstrings and block comments
    return re.sub(r'--[^\n]*', ' ', src)


def top_colon(s):
    depth = 0
    for i, ch in enumerate(s):
        if ch in '([{⦃⟨':
            depth += 1
        elif ch in ')]}⦄⟩':
            depth -= 1
        elif ch == ':' and depth == 0 and not s[i:i + 2] == ':=':
            return i
    return -1


def top_groups(s):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([{⦃':
            if depth == 0:
                cur = ''
                depth += 1
                continue
            depth += 1
        elif ch in ')]}⦄':
            depth -= 1
            if depth == 0:
                out.append(cur)
                continue
        if depth > 0:
            cur += ch
    return out


def norm(s):
    s = re.sub(r'\s+', ' ', s).strip()
    while s.startswith('(') and s.endswith(')') and balanced(s[1:-1]):
        s = s[1:-1].strip()
    return s


def balanced(s):
    d = 0
    for ch in s:
        d += ch == '('
        d -= ch == ')'
        if d < 0:
            return False
    return d == 0


TO = r"type_of%\s*@([\w'.]*[\w'])(?:\.\{[^}]*\})?"


def split_top(s, sep):
    out, depth, cur, i = [], 0, '', 0
    while i < len(s):
        ch = s[i]
        if ch in '([{⦃⟨':
            depth += 1
        elif ch in ')]}⦄⟩':
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += ch; i += 1
    out.append(cur)
    return [norm(x) for x in out]


def is_frozen_item(x):
    m = re.fullmatch(TO, norm(x))
    return bool(m) and not re.search(r'(^|\.)Reader', m.group(1))


def aliases_of(paths):
    """`theorem t : S = type_of% @X := rfl` (or the reverse) makes the name S an alias of `type_of% @X`."""
    al = {}
    for p in paths:
        src = strip_comments(open(p, encoding='utf-8').read())
        for a_, x in re.findall(r"(?:theorem|lemma|example)\s*[\w.'«»]*\s*:\s*\(?([A-Za-z_][\w.']*)\)?\s*=\s*" + TO + r"\s*:=\s*(?:by\s+)?rfl", src):
            al[a_] = x
        for x, a_ in re.findall(r"(?:theorem|lemma|example)\s*[\w.'«»]*\s*:\s*" + TO + r"\s*=\s*\(?([A-Za-z_][\w.']*)\)?\s*:=\s*(?:by\s+)?rfl", src):
            al[a_] = x
    return al


def subst(text, al):
    for a_, x in al.items():
        text = re.sub(r"(?<![\w.'])" + re.escape(a_) + r"(?![\w'])", 'type_of% @' + x, text)
    return text


def classify(path, al=None):
    """{reading name (as written after @): [(kind, theorem, detail)]}"""
    al = al or {}
    raw = open(path, encoding='utf-8').read()
    src = strip_comments(raw)
    res = {}
    decls = re.split(r'(?m)^(?=\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|noncomputable|section|namespace|end|open|variable)\b)', src)
    for d in decls:
        m = re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(theorem|lemma)\s+([\w.\'«»]+)(.*)', d, flags=re.S)
        if not m:
            for x in re.findall(TO, d):
                res.setdefault(x.rstrip('.'), []).append(('OTHER-SHAPE', '(non-theorem)', ''))
            continue
        name, rest = m.group(2), m.group(3)
        head = rest.split(':=', 1)[0] if ':=' in rest else rest.split(' by', 1)[0]
        if re.search(r'=\s*' + TO + r'\s*$', norm(head)) or re.search(TO + r'\s*=', head):
            continue  # an alias check `S = type_of% @X := rfl`, not a closure
        head = subst(head, al)
        c = top_colon(head)
        binders, stmt = (head[:c], head[c + 1:]) if c >= 0 else (head, '')
        st = norm(stmt)
        names = [x.rstrip('.') for x in re.findall(TO, st)]
        groups = top_groups(binders)
        # Binders that only assume a frozen (outside, proved by the solution) theorem's statement,
        # `(h : type_of% @F)` with F not a reading, are the frozen ⇒ reading direction, not a bridge;
        # `{u v}` with no colon binds universe-like names only.
        def frozen_hyp(g):
            parts = g.split(':', 1)
            return len(parts) == 2 and is_frozen_item(parts[1])
        hasb = any(not frozen_hyp(g) and not re.fullmatch(r"[\w'\s,]+", g) for g in groups)
        # statement: [frozen →]* (X₁ ∧ … ∧ Xₖ), or frozen ↔ X
        arrows = split_top(st, '→')
        ante, cons = arrows[:-1], arrows[-1]
        shape_ok = all(is_frozen_item(a_) for a_ in ante)
        iff = split_top(cons, '↔')
        if len(iff) == 2 and (is_frozen_item(iff[0]) or is_frozen_item(iff[1])):
            conj = [iff[1] if is_frozen_item(iff[0]) else iff[0]]
        else:
            conj = split_top(cons, '∧')
        shape_ok = shape_ok and all(re.fullmatch(TO, x) for x in conj)
        closed_here = {re.fullmatch(TO, x).group(1).rstrip('.') for x in conj if re.fullmatch(TO, x)} if shape_ok else set()
        for x in names:
            if hasb:
                kind = 'CONDITIONAL'
            elif x in closed_here:
                kind = 'EXACT' if st == 'type_of% @' + x or re.fullmatch(TO, st) else 'FROZEN⇒'
            elif re.search(r'¬', st):
                kind = 'NEGATED'
            else:
                kind = 'OTHER-SHAPE'
            det = re.sub(r'\s+', ' ', binders).strip()[:160] if hasb else st[:160]
            res.setdefault(x, []).append((kind, name, det))
        if not hasb and 'Frozen.' in st:
            for x in set(re.findall(r'[A-Za-z_][\w\']*\.[\w.\']+', st)):
                res.setdefault(x, []).append(('FROZEN-FORM', name, st[:160]))
    # mentions that survive only in comments
    for x in re.findall(TO, raw):
        x = x.rstrip('.')
        if x not in res:
            res.setdefault(x, []).append(('COMMENT-ONLY', '', ''))
    return res


OK = {'EXACT', 'FROZEN⇒', 'FROZEN-FORM'}


def judge(reading, closures):
    names = old.theorems(reading)
    info = {}
    al = aliases_of(closures)
    for c in closures:
        for k, v in classify(c, al).items():
            info.setdefault(k, []).extend((kind, t, det, c) for kind, t, det in v)
    used_old = set()
    for c in closures:
        used_old |= old.closure_mentions(c)
    rows = []
    for n in names:
        def match(u):
            return u == n or u.endswith('.' + n) if '.' not in n else u == n
        old_hit = any(match(u) for u in used_old)
        ents = [e for u, es in info.items() if match(u) for e in es]
        new_hit = any(e[0] in OK for e in ents)
        rows.append((n, old_hit, new_hit, ents))
    return rows


def main():
    if sys.argv[1] == '--manifest':
        root = os.path.dirname(os.path.dirname(os.path.abspath(sys.argv[2])))
        total = diff = 0
        for line in open(sys.argv[2], encoding='utf-8'):
            if line.startswith('#') or '|' not in line:
                continue
            cells = [c.strip() for c in line.split('|')]
            extra = cells[-1].split()
            reads = [os.path.join(root, e.split('=', 1)[1]) for e in extra if e.startswith('Readings.')]
            clos = [os.path.join(root, e.split('=', 1)[1]) for e in extra if e.startswith('Closure.')]
            for r in reads:
                if not os.path.exists(r):
                    continue
                for n, o, nw, ents in judge(r, [c for c in clos if os.path.exists(c)]):
                    total += 1
                    if o and not nw:
                        diff += 1
                        kinds = sorted(set(e[0] for e in ents))
                        ex = next((e for e in ents if e[0] == 'CONDITIONAL'), ents[0] if ents else None)
                        print(f"{cells[0]}\t{n}\t{','.join(kinds)}\t{ex[1] if ex else ''}\t{ex[2] if ex else ''}")
        print(f'# reading theorems on manifest lines: {total}; closed by coverage.py but not by this rule: {diff}')
        return
    reading, closures = sys.argv[1], sys.argv[2:]
    bad = 0
    for n, o, nw, ents in judge(reading, closures):
        kinds = ','.join(sorted(set(e[0] for e in ents))) or '-'
        print(f"{'closed   ' if nw else 'NOT CLOSED'}  {n}  [{kinds}]  (coverage.py: {'closed' if o else 'UNCOVERED'})")
        bad += not nw
    print(f'# {sum(1 for r in judge(reading, closures) if r[2])}/{len(judge(reading, closures))} reading theorems closed (strict)')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
