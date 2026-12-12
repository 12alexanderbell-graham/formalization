#!/usr/bin/env python3
"""Compile A5 paper-3 Theorem C modules for reader G (run 2026-12-12T0428Z, module prefix `G3.`, this folder; adapted from run 1828Z c3_build.py; also maps run 1828Z's `C3.` modules and `Readings.Lat3G`) and every
module they import from earlier runs, against Anthropic's lattices build at the pin (/home/claude/outside/z23/lattices,
.lake/packages linked to the pin env), into $LATW (default /home/claude/lat-work).
The map module -> file of earlier runs is read from the manifest line A-lat-papers2to4 (validation/external_replays.txt),
so this script builds exactly what the replay builds. Usage: b4_build.py [Module ...] (default: every B4 module).
Import order, unchanged modules skipped, two compile slots (flock). Adapted from run 1428Z's fwd_build.py."""
import os, re, subprocess, sys, shutil, filecmp
REPO = '/home/claude/formalization'
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = {}
for line in open(f'{REPO}/validation/external_replays.txt'):
    if line.startswith('A-lat-papers2to4 '):
        for tok in line.split('|')[7].split():
            if '=' in tok:
                m, p = tok.split('=', 1); SRC[m] = f'{REPO}/{p}'
C3DIR = f'{REPO}/runs/2026-12-11T1828Z/A/lat3/C3'
for fn in sorted(os.listdir(C3DIR)):
    if fn.endswith('.lean'): SRC['C3.' + fn[:-5]] = f'{C3DIR}/{fn}'
SRC['Readings.Lat3G'] = f'{REPO}/runs/2026-12-11T2228Z/A/lat3/readerG/reading.lean'
for fn in sorted(os.listdir(HERE)):
    if fn.endswith('.lean'): SRC['G3.' + fn[:-5]] = f'{HERE}/{fn}'
W = os.environ.get('LATW', '/home/claude/lat-work'); LAT = '/home/claude/outside/z23/lattices'
env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH'])
LP = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=LAT, env=env, capture_output=True, text=True).stdout.strip()
os.makedirs(W, exist_ok=True); open(f'{W}/.leanpath', 'w').write(LP)
env['PATH'] = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.34.1/bin') + ':' + env['PATH']
env['LEAN_PATH'] = W + ':' + LP
def imports(m): return [x for x in re.findall(r'^import\s+(\S+)', open(SRC[m]).read(), re.M) if x in SRC]
order, seen = [], set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for i in imports(m): visit(i)
    order.append(m)
targets = sys.argv[1:] or sorted(k for k in SRC if k.startswith('G3.') and k != 'G3.ClosureThmCG')
for t in targets: visit(t)
# Run 2026-12-12T0428Z (annex LIV): a background build started before the writers' dispatch copied writer I's
# half-written Inv.lean into lat-work, failed on it, and never printed its DONE marker; three writers then waited or
# compiled around it. With COMMITTED=1 every module of this folder is built from its committed blob (git HEAD), so a
# build that overlaps the writers always sees the stubs, never a draft.
if os.environ.get('COMMITTED') == '1':
    import tempfile
    snap = tempfile.mkdtemp(prefix='g3commit')
    for m in order:
        if os.path.dirname(SRC[m]) == HERE:
            rel = os.path.relpath(SRC[m], REPO)
            blob = subprocess.run(['git', 'show', f'HEAD:{rel}'], cwd=REPO, capture_output=True, text=True, check=True).stdout
            SRC[m] = os.path.join(snap, os.path.basename(SRC[m])); open(SRC[m], 'w').write(blob)
rebuilt = set(); fail = False
for m in order:
    rel = m.replace('.', '/'); lean = f'{W}/{rel}.lean'; olean = f'{W}/{rel}.olean'
    os.makedirs(os.path.dirname(lean), exist_ok=True)
    if os.path.exists(olean) and os.path.exists(lean) and filecmp.cmp(SRC[m], lean, shallow=False) \
            and not (set(imports(m)) & rebuilt):
        continue
    shutil.copy(SRC[m], lean)
    if os.path.exists(olean): os.remove(olean)
    cmd = ['lean', '-DautoImplicit=false', f'--root={W}', '-o', olean, lean]
    p = subprocess.run(['flock', '-n', '-E', '200', '/tmp/lat-compile-slot1'] + cmd, env=env, capture_output=True, text=True)
    if p.returncode == 200:
        p = subprocess.run(['flock', '/tmp/lat-compile-slot2'] + cmd, env=env, capture_output=True, text=True)
    out = '\n'.join(l for l in (p.stdout + p.stderr).splitlines() if 'deprecated' not in l)
    open(f'{W}/{rel}.log', 'w').write(p.stdout + p.stderr)
    rebuilt.add(m)
    ax = [l for l in out.splitlines() if 'depends on axioms' in l]
    bad = [l for l in ax if 'sorryAx' in l or not re.search(r'\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend', l)]
    # Run 1828Z (annex LIV, writer X1's report): a module with `sorry` but no `#print axioms` used to print OK.
    nsorry = out.count("declaration uses 'sorry'") + out.count('declaration uses `sorry`')
    tag = 'FAIL' if p.returncode != 0 else ('SORRY' if nsorry else 'OK')
    print(f'{tag} {m}  ({len(ax)} axioms lines, {len(bad)} non-standard or sorry, {nsorry} sorry warnings)', flush=True)
    if p.returncode != 0:
        print('\n'.join(l for l in out.splitlines() if 'error' in l or l.startswith(' '))[:4000]); sys.exit(1)
