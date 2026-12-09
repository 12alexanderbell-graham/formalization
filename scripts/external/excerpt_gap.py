#!/usr/bin/env python3
"""Headline statements of a manuscript's introduction that the blind readers' excerpt does not contain
(run 2026-12-09T2228Z; found by the sampled re-audit of O85: Theorem 1.2 of the manuscript sits after the
excerpt's last line, has no blind reading and no frozen statement, and the verdict row says nothing).

  python3 scripts/external/excerpt_gap.py <families.tsv> <openai/math clone>   (families.tsv of run 2026-12-09T2228Z: runs/2026-12-09T2228Z/excerpt_gap/)
  For a new brief: one line for the family (OID, scope doc, family folder with sources/, paper dirs), before committing it.

families.tsv: OID, scope doc, family folder (with sources/), paper directories (space separated).
For each family: every theorem/corollary/proposition-like environment of the introduction (the section titled
Introduction, or a file named introduction*.tex) whose text is not in the excerpt files `sources/*.tex`.
Matching is on normalized text (whitespace and TeX commands removed, first 120 characters), so an excerpt
that quotes the statement verbatim counts as containing it.
"""
import glob
import os
import re
import sys

ENV = r'(theorem|thm|maintheorem|mainthm|corollary|cor|proposition|prop|conjecture)\*?'


def norm(s):
    s = re.sub(r'%[^\n]*', ' ', s)
    s = re.sub(r'\\label\{[^}]*\}', ' ', s)
    s = re.sub(r'\\[a-zA-Z]+\*?', ' ', s)
    s = re.sub(r'[^A-Za-z0-9]+', '', s)
    return s.lower()


def intro_text(paper_dir):
    out = []
    files = sorted(glob.glob(os.path.join(paper_dir, '**', '*.tex'), recursive=True))
    for f in files:
        src = open(f, encoding='utf-8', errors='replace').read()
        if re.search(r'introduction[^/]*\.tex$', os.path.basename(f), re.I):
            out.append((f, src))
            continue
        m = re.search(r'\\section\*?\{\s*Introduction\s*\}', src, re.I)
        if m:
            rest = src[m.end():]
            n = re.search(r'\\section\*?\{', rest)
            out.append((f, rest[:n.start()] if n else rest))
        elif not re.search(r'\\section', src) and re.search(r'\\begin\{abstract\}', src):
            pass
    return out


def main():
    rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1], encoding='utf-8') if l.strip()]
    clone = sys.argv[2]
    total_env = total_gap = 0
    for oid, doc, fam, papers in rows:
        exc = ''.join(open(f, encoding='utf-8', errors='replace').read()
                      for f in glob.glob(os.path.join(fam, 'sources', '*.tex')))
        en = norm(exc)
        gaps, n_env = [], 0
        for p in papers.split():
            for f, txt in intro_text(os.path.join(clone, p)):
                for m in re.finditer(r'\\begin\{' + ENV + r'\}(\[[^\]]*\])?(.*?)\\end\{\1\*?\}', txt, re.S):
                    n_env += 1
                    body = norm(m.group(3))[:120]
                    if body and body not in en:
                        lab = re.search(r'\\label\{([^}]*)\}', m.group(3))
                        first = re.sub(r'\s+', ' ', m.group(3)).strip()[:150]
                        gaps.append(f"{m.group(1)} {lab.group(1) if lab else '(no label)'} {os.path.relpath(f, clone)}: {first}")
        total_env += n_env
        total_gap += len(gaps)
        print(f"{oid}\tintro statements {n_env}\tnot in excerpt {len(gaps)}")
        for g in gaps:
            print(f"    {g}")
    print(f"# {len(rows)} families; introduction statements {total_env}; not in the readers' excerpt {total_gap}")


if __name__ == '__main__':
    main()
