#!/usr/bin/env python3
"""Write a verbatim excerpt file for a blind reading brief (run 2026-12-02T1228Z, annex LIV).

  python3 scripts/external/make_excerpt.py <openai/math clone> <paper build dir under preprints/> <out.tex> \
      <file>:<first>-<last> [<file>:<first>-<last> ...]

Why: every target-O batch since O1 wrote its `sources/excerpts.tex` by hand in the same format (a first line naming
the paper's build directory, the pin, each file's sha256 prefix and line range; then each range verbatim under a
`% --- <file> lines a-b` header). Hand-copying risks a dropped line or a range that does not match the header (run
2026-12-02T0028Z's O67 brief named a range that did not exist). This script copies exactly the ranges it names.
"""
import hashlib
import os
import subprocess
import sys


def main():
    clone, build, out = sys.argv[1], sys.argv[2], sys.argv[3]
    specs = sys.argv[4:]
    pin = subprocess.run(['git', '-C', clone, 'rev-parse', '--short=7', 'HEAD'], capture_output=True,
                         text=True).stdout.strip()
    base = os.path.join(clone, 'preprints', build, 'build')
    heads, bodies = [], []
    for s in specs:
        f, rng = s.rsplit(':', 1)
        a, b = (int(x) for x in rng.split('-'))
        data = open(os.path.join(base, f), 'rb').read()
        lines = data.decode('utf-8').split('\n')
        if not (1 <= a <= b <= len(lines)):
            sys.exit(f'{f}: range {a}-{b} outside 1-{len(lines)}')
        sha = hashlib.sha256(data).hexdigest()[:16]
        heads.append(f'{f} sha256 {sha} lines {a}-{b}')
        bodies.append(f'% --- {f} lines {a}-{b}\n' + '\n'.join(lines[a - 1:b]))
    os.makedirs(os.path.dirname(out) or '.', exist_ok=True)
    with open(out, 'w', encoding='utf-8') as fh:
        fh.write(f'% Excerpt of preprints/{build}/build (openai/math {pin}): ' + '; '.join(heads) + '; verbatim.\n')
        fh.write('\n'.join(bodies) + '\n')
    print(out, hashlib.sha256(open(out, 'rb').read()).hexdigest()[:16])


if __name__ == '__main__':
    main()
