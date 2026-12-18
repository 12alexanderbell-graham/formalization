#!/usr/bin/env python3
"""NOT DONE target-O rows whose open claim was filed as having no frozen counterpart (UNDISCLOSED, "not closable")
without a recorded search of the outside library, with the library build to search it in (run 2026-12-18T0427Z,
annex LIV).

  python3 scripts/external/lib_search_queue.py            (prints one line per row, then a count)
  python3 scripts/external/lib_search_queue.py --no-gh    (no artifact lookup)

Why: twice in two runs a claim filed as "no frozen counterpart, undisclosed, not closable" was proved in the release's
own library (O83's flat-jet corollary, run 2026-12-18T0227Z; O157's box independence and norm continuity of the
dynamics, closed outright by run 2026-12-18T0427Z from `dynamics_tendsto_exhausting` and `dynamics_continuous`).
The 2026-12-12 adjudications compared each reading with the comparator challenge only. A frozen challenge is the
part of a release that OpenAI chose to state; its library proves more. When the session cannot read the outside
source (GitHub scope), the library is readable only from a replay job's build artifact (fetch_build.sh, two days),
so this queue says, per row, which of the family's manifest lines has an unexpired build now.

For each row: the family's manifest lines (by the challenge names in the row's title cell, and every `O-…` line name
in the row), the unexpired `ext-build-<line>` artifacts, and whether the row already records a library search
(`lib_probe`, `release_search`, "library searched", "OpenAI's library"). Search with:
  scripts/external/fetch_build.sh <line> <dir>; PIN=<pin env> ART=<dir> scripts/external/lib_probe.sh '<solution module>' -s '<words>'
and, on the same build, PIN=<pin env> ART=<dir> scripts/external/lib_hedge_scan.sh '<solution module>' (run 2026-12-18T0827Z:
declarations whose names say the library proves less, e.g. O152's `*_in_proved_region`; a partial result closes no
reading quantified over every parameter: state the residual hypothesis in Lean instead, PROMPT working note).
"""
import json
import re
import subprocess
import sys

OPEN = re.compile(r'no frozen counterpart|[Uu]ndisclosed|UNDISCLOSED|[Nn]ot CLOSABLE|not closable')
# Run 2026-12-18T1027Z (annex LIV): the queue read the verdict cell only and only "undisclosed" wording, so a row whose
# open claim sits in the finding cell as "has no Lean statement" or as a DISCLOSED gap never came up (O33: Corollary
# 1.2 "H is not a coordinate of P" was filed 2026-11-27 as disclosed, no Lean statement, and its first half follows
# from the frozen theorem in 40 lines; O24's disclosed corollary, run 2026-12-18T0627Z, the same). A disclosed gap says
# the RELEASE did not state the claim; it does not say the claim fails to follow from what the release proves. Such
# rows are listed with the tag DISCLOSED: search the library and try to derive the claim from the frozen theorem.
DISC = re.compile(r'no Lean statement|not separately formalized|not formalized|not included|[Dd]isclosed|DISCLOSED')
SEARCHED = re.compile(r'lib_probe|release_search|[Ll]ibrary searched|OpenAI\'s library|in the library|from the library')


def manifest():
    lines = {}
    for l in open('validation/external_replays.txt'):
        if l.startswith('#') or not l.strip():
            continue
        f = [x.strip() for x in l.split('|')]
        if len(f) >= 7:
            lines[f[0]] = f
    return lines


def artifacts():
    names = set()
    repo = subprocess.run(['git', 'remote', 'get-url', 'origin'], capture_output=True, text=True).stdout.strip()
    repo = re.sub(r'.*github.com[:/]', '', repo).removesuffix('.git')
    for page in range(1, 11):
        r = subprocess.run(['gh', 'api', f'repos/{repo}/actions/artifacts?per_page=100&page={page}'],
                           capture_output=True, text=True)
        if r.returncode != 0:
            print(f'# artifact lookup failed on page {page}: {r.stderr.strip()[:200]}')
            break
        arts = json.loads(r.stdout).get('artifacts', [])
        if not arts:
            break
        for a in arts:
            if not a['expired'] and a['name'].startswith('ext-build-'):
                names.add(a['name'][len('ext-build-'):])
    return names


def main():
    use_gh = '--no-gh' not in sys.argv
    man = manifest()
    arts = artifacts() if use_gh else set()
    n = 0
    for l in open('validation/EXTERNAL_O.md'):
        m = re.match(r'^\| (O\d+) \|([^|]*)\|([^|]*)\|', l)
        if not m:
            continue
        oid, title, verdict = m.group(1), m.group(2), m.group(3)
        if not re.match(r'[\s*~]*NOT DONE', verdict):
            continue
        undisclosed = bool(OPEN.search(verdict))
        if not undisclosed and not DISC.search(l):
            continue
        chals = set(re.findall(r'`([A-Z][A-Za-z0-9]+)`', title))
        fam = sorted({k for k, f in man.items() if f[5].split('.')[-1] in chals} |
                     {x for x in re.findall(r'\b(O-[a-z0-9-]+)', l) if x in man})
        have = [x for x in fam if x in arts]
        searched = bool(SEARCHED.search(l))
        n += 1
        tag = '' if undisclosed else 'DISCLOSED/NO LEAN STATEMENT (derive from the frozen theorem?) '
        print(f"{oid}: {tag}library search {'RECORDED' if searched else 'NOT RECORDED'}; lines {' '.join(fam) or '-'}; "
              f"unexpired builds {' '.join(have) or ('none' if use_gh else 'not looked up')}")
    print(f'# {n} NOT DONE rows rest on a claim with no frozen counterpart, disclosed or not (search the library and try a derivation from the frozen theorem before filing it; '
          f'run lib_hedge_scan.sh on each build too)')


if __name__ == '__main__':
    main()
