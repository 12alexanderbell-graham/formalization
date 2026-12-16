#!/usr/bin/env python3
r"""Write a verbatim excerpt file for a blind reading brief (run 2026-12-02T1228Z, annex LIV).

  python3 scripts/external/make_excerpt.py <openai/math clone> <paper build dir under preprints/> <out.tex> \
      <file>:<first>-<last> [<file>:<first>-<last> ...]

Why: every target-O batch since O1 wrote its `sources/excerpts.tex` by hand in the same format (a first line naming
the paper's build directory, the pin, each file's sha256 prefix and line range; then each range verbatim under a
`% --- <file> lines a-b` header). Hand-copying risks a dropped line or a range that does not match the header (run
2026-12-02T0028Z's O67 brief named a range that did not exist). This script copies exactly the ranges it names.

Run 2026-12-16T0427Z (annex LIV): (1) the build directory may be `-`: then every <file> is a path relative to the
clone's root (CONTENTS.md, lean/docs/NNN.md, preprints/.../main.tex), for briefs that quote the index, the scope
document and several papers (rounds 2-4 of family 382 hand-rolled such files with inline scripts). (2) A range that
cuts a statement in half is refused: round 4's excerpt ended lines 185-217 and 295-377 three and nine lines before
`\end{theorem}`, so the second paragraph of Theorem thm:padic-logarithms and the conclusion of Leopoldt/Gross-Kuz'min
(ii) were missing, and two readers wrote those claims from the brief's paraphrase instead of the source. The check:
in each range, every \begin{E} of a statement-like environment (theorem, lemma, corollary, proposition, definition,
conjecture, claim, remark, example, equation, align) has its \end{E} and the reverse, and display math \[ ... \]
is balanced. Pass --allow-cut to accept a cut range on purpose (say why in the brief).
"""
import re
import hashlib
import os
import subprocess
import sys

ENVS = ('theorem', 'lemma', 'corollary', 'proposition', 'definition', 'conjecture', 'claim', 'remark', 'example',
        'equation', 'align', 'proof')


def balance_problems(text):
    """Statement-like environments and display math that a range opens without closing, or closes without opening."""
    text = re.sub(r'(?<!\\)%.*', '', text)   # TeX comments
    probs = []
    for e in ENVS:
        opened = len(re.findall(r'\\begin\{' + e + r'\*?\}', text))
        closed = len(re.findall(r'\\end\{' + e + r'\*?\}', text))
        if e == 'proof':   # a quoted statement may stop before its proof ends; only an \end without \begin is a cut
            if closed > opened:
                probs.append(f'\\end{{{e}}} without \\begin')
            continue
        if opened != closed:
            probs.append(f'{opened} \\begin{{{e}}} vs {closed} \\end{{{e}}}')
    if text.count('\\[') != text.count('\\]'):
        probs.append(f"display math: {text.count(chr(92) + '[')} \\[ vs {text.count(chr(92) + ']')} \\]")
    return probs


def main():
    args = [a for a in sys.argv[1:] if a != '--allow-cut']
    allow_cut = len(args) != len(sys.argv) - 1
    clone, build, out = args[0], args[1], args[2]
    specs = args[3:]
    pin = subprocess.run(['git', '-C', clone, 'rev-parse', '--short=7', 'HEAD'], capture_output=True,
                         text=True).stdout.strip()
    base = clone if build == '-' else os.path.join(clone, 'preprints', build, 'build')
    cuts = []
    heads, bodies = [], []
    for s in specs:
        f, rng = s.rsplit(':', 1)
        a, b = (int(x) for x in rng.split('-'))
        data = open(os.path.join(base, f), 'rb').read()
        lines = data.decode('utf-8').split('\n')
        if not (1 <= a <= b <= len(lines)):
            sys.exit(f'{f}: range {a}-{b} outside 1-{len(lines)}')
        cut = balance_problems('\n'.join(lines[a - 1:b]))
        if cut:
            cuts.append(f'{f}:{a}-{b}: ' + '; '.join(cut))
        sha = hashlib.sha256(data).hexdigest()[:16]
        heads.append(f'{f} sha256 {sha} lines {a}-{b}')
        bodies.append(f'% --- {f} lines {a}-{b}\n' + '\n'.join(lines[a - 1:b]))
    if cuts and not allow_cut:
        sys.exit('REFUSED: a range cuts a statement (widen it, or pass --allow-cut and say why in the brief):\n  '
                 + '\n  '.join(cuts))
    os.makedirs(os.path.dirname(out) or '.', exist_ok=True)
    with open(out, 'w', encoding='utf-8') as fh:
        fh.write(f'% Excerpt of {"the clone root" if build == "-" else "preprints/" + build + "/build"} (openai/math {pin}): ' + '; '.join(heads) + '; verbatim.\n')
        fh.write('\n'.join(bodies) + '\n')
    print(out, hashlib.sha256(open(out, 'rb').read()).hexdigest()[:16])


if __name__ == '__main__':
    main()
