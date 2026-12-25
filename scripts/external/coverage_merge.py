#!/usr/bin/env python3
"""Merge `#closure_coverage` outputs of several Lean environments into one count (run 2026-12-10T0028Z, annex LIV).

  python3 scripts/external/coverage_merge.py <log> [<log> ...]   (prints COVERAGE lines in the checker's format)

Why: replay.sh runs the statement-level coverage check in ONE file that imports every Readings/Closure module
of a line. O-diluted-abc's closure modules cannot be imported together (`Closure.DWellA` and `Closure.DFunB`
both declare `ClosureD.Vs_pos`; each builds, they are never imported by the same module), so that file
fails ("environment already contains"), and the line had no count. replay.sh then runs the check once per
Closure module (that module and what it imports) and once with the Readings modules alone (so a claim no
closure mentions is still counted), and this script merges the results.
Rule: a claim is closed when some environment reports it closed (each environment is a real Lean environment,
and a claim is the same constant of the same Readings module in all of them); otherwise it is NOT CLOSED with
the notes of every environment. A log with no `COVERAGE n/m` line makes the merge fail (exit 1).
"""
import re
import sys

claims, closed, notes = [], {}, {}
# Run 2026-12-12T0628Z (annex LIV): replay.sh may split the Readings modules over several environments
# (coverage_lean_R<k>.log, when they cannot be imported together). A claim is identified by its name only, so a
# name reported by two such environments would merge two different statements: refuse.
# Run 2026-12-16T2027Z (annex LIV): coverage_check.lean now prints `COVCLAIM <claim> <module>`; a name reported by two
# Readings environments with the SAME declaring module is one claim seen twice (a Readings module that imports another,
# O167 `Readings.LangPinned` importing `Readings.LangA`), not ambiguous. Without module lines the old refusal stands.
seen_r = {}
mod_r = {}
for path in sys.argv[1:]:
    if re.search(r'coverage_lean_R\d+\.log$', path):
        txt_r = open(path, encoding='utf-8', errors='replace').read()
        mods = dict(re.findall(r'COVCLAIM\s+(\S+)\s+(\S+)', txt_r))
        for x in set(re.findall(r'COVERAGE (?:closed|NOT CLOSED)\s+(\S+)', txt_r)):
            if x in seen_r and x in mods and mod_r.get(x) == mods[x]:
                continue
            if x in seen_r:
                print(f'coverage_merge: claim name {x} is reported by two Readings environments ({seen_r[x]}, {path}): ambiguous')
                sys.exit(1)
            seen_r[x] = path
            if x in mods: mod_r[x] = mods[x]
for path in sys.argv[1:]:
    txt = open(path, encoding='utf-8', errors='replace').read()
    if not re.search(r'COVERAGE \d+/\d+ reading claims closed', txt):
        print(f'coverage_merge: {path} has no count')
        sys.exit(1)
    for ln in txt.splitlines():
        i = ln.find('COVERAGE ')
        if i < 0:
            continue
        s = ln[i + len('COVERAGE '):].strip()
        m = re.match(r'closed\s+(\S+)\s+by\s+(\S+)', s)
        if m:
            x = m.group(1)
            if x not in claims: claims.append(x)
            closed.setdefault(x, m.group(2))
            continue
        m = re.match(r'NOT CLOSED\s+(\S+)\s*(.*)$', s)
        if m:
            x = m.group(1)
            if x not in claims: claims.append(x)
            if m.group(2) not in ('', '[]'):
                notes.setdefault(x, []).append(m.group(2))
# Run 2026-12-25T1227Z (annex LIV): `COVTOOL` lines (a Readings module imported only as a tool, whose claims are not
# this line's: `#closure_coverage … | <tools>`) were dropped here, so the first merged run with a tool marker
# (O-shaav-h1, 51771332336: 34 environments, COVERAGE 2/3) printed the right count but no line showing that the marker
# took effect. Pass them through, one line per tool: in how many environments it was imported, the largest number of
# its claims left out, or that no environment imported it.
tool_in, tool_out, tool_n = {}, {}, {}
for path in sys.argv[1:]:
    for ln in open(path, encoding='utf-8', errors='replace').read().splitlines():
        m = re.search(r"COVTOOL (\S+): imported as a tool, (\d+) sorry'd claims", ln)
        if m:
            tool_in[m.group(1)] = tool_in.get(m.group(1), 0) + 1
            tool_n[m.group(1)] = max(tool_n.get(m.group(1), 0), int(m.group(2)))
            continue
        m = re.search(r'COVTOOL (\S+): not imported in this environment', ln)
        if m:
            tool_out[m.group(1)] = tool_out.get(m.group(1), 0) + 1
for t in sorted(set(tool_in) | set(tool_out)):
    if t in tool_in:
        print(f"COVTOOL {t}: imported as a tool in {tool_in[t]} of {len(sys.argv) - 1} environments, "
              f"up to {tool_n[t]} sorry'd claims of its own line not counted here")
    else:
        print(f'COVTOOL {t}: not imported in any of {len(sys.argv) - 1} environments')
print(f'COVERAGE input: merged from {len(sys.argv) - 1} environments (closure modules that cannot be imported together)')
for x in sorted(claims):
    if x in closed:
        print(f'COVERAGE closed     {x}  by {closed[x]}')
    else:
        print(f'COVERAGE NOT CLOSED {x}  {" ".join(notes.get(x, [])) or "[]"}')
print(f'COVERAGE {sum(1 for x in claims if x in closed)}/{len(claims)} reading claims closed (statement level)')
