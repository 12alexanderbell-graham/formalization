#!/usr/bin/env python3
"""Split a target-O closure that uses several comparator challenges into one module per manifest line
(run 2026-12-03T1228Z, annex LIV).

  python3 scripts/external/split_closure.py <decls.tsv> <Closure.lean> <keep target> <out.lean> [<all targets> ...]

<decls.tsv> is the output of `lake env lean --run scripts/external/decl_targets.lean <Closure module> <targets...>`
(declaration, first line, last line, frozen targets reached). The output file is the closure with every declaration
removed that reaches a frozen target other than <keep target> (and its `#print axioms` line); declarations that reach
no target (bridges, auditor lemmas) stay in every part. A declaration that reaches <keep target> and another target
cannot be split: the script stops and names it.

Why: `module_axioms.lean` treats only the manifest line's own targets as leaves, so a closure module that uses two
challenges' frozen theorems fails on both lines. Keep both `import ComparatorChallenges.*` lines (auditor lemmas may
use the other challenge's definitions) and add `@ComparatorChallenges.<other>` to the manifest line: the other
challenge's `sorry` is then imported but never reached, which the axiom gate checks.
"""
import re
import sys


def main():
    tsv, src, keep, out = sys.argv[1:5]
    rows = []
    for ln in open(tsv, encoding='utf-8'):
        parts = ln.rstrip('\n').split('\t')
        if len(parts) != 4 or not parts[1].isdigit():
            continue
        name, a, b, hit = parts
        hits = set() if hit == '-' else set(hit.split(','))
        rows.append((name, int(a), int(b), hits))
    both = [r[0] for r in rows if keep in r[3] and len(r[3]) > 1]
    if both:
        sys.exit('cannot split, reaches several targets: ' + ', '.join(both))
    drop = [r for r in rows if r[3] and keep not in r[3]]
    kept = {r[0] for r in rows if r not in drop}
    lines = open(src, encoding='utf-8').read().split('\n')
    dead = set()
    for _, a, b, _ in drop:
        dead |= set(range(a, b + 1))
    dropped = {r[0] for r in drop}

    def removed_name(arg):
        cands = [n for n in dropped if n == arg or n.endswith('.' + arg)]
        keeps = [n for n in kept if n == arg or n.endswith('.' + arg)]
        return bool(cands) and not keeps

    res = []
    for i, ln in enumerate(lines, 1):
        if i in dead:
            continue
        m = re.match(r'\s*#print\s+axioms\s+(\S+)', ln)
        if m and removed_name(m.group(1).lstrip('@')):
            continue
        res.append(ln)
    open(out, 'w', encoding='utf-8').write('\n'.join(res))
    print(f'{out}: kept {len(kept)} declarations, removed {len(dropped)} (reaching other targets)')


if __name__ == '__main__':
    main()
