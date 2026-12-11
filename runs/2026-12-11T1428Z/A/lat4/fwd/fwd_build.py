#!/usr/bin/env python3
"""Compile the A5 paper-4 forward-direction modules (run 2026-12-11T1428Z) and everything they import from earlier runs
(reader A's and B's readings, run 0228Z's bridges, run 0428Z's Machine4 chain, run 1228Z's Rev4 chain) into $LATW
(default /home/claude/lat-work) against Anthropic's lattices build at the pin (/home/claude/outside/z23/lattices, its
.lake/packages linked to the pin env). Usage: fwd_build.py [Module ...] (default: every Fwd4 module); import order,
skipping unchanged modules; two compile slots (flock). Adapted from runs/2026-12-11T1228Z/A/lat4/rev/rev_build.py."""
import os, re, subprocess, sys, shutil, filecmp
R = '/home/claude/formalization/runs'
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = {'Readings.Lat4A': f'{R}/2026-12-11T0028Z/A/lat4/A/reading.lean',
       'Readings.Lat4B': f'{R}/2026-12-11T0028Z/A/lat4/B/reading.lean',
       'Rev4.StackMachine': f'{R}/2026-12-04T0228Z/tm2/StackMachine.lean',
       'Rev4.Compose': f'{R}/2026-12-04T0028Z/tm2/Compose.lean'}
for fn in os.listdir(f'{R}/2026-12-11T0228Z/A/lat4/bridge'):
    if fn.endswith('.lean'): SRC['Closure.' + fn[:-5]] = f'{R}/2026-12-11T0228Z/A/lat4/bridge/{fn}'
for fn in os.listdir(f'{R}/2026-12-11T0428Z/A/lat4/machine'):
    if fn.endswith('.lean'): SRC['Machine4.' + fn[:-5]] = f'{R}/2026-12-11T0428Z/A/lat4/machine/{fn}'
for fn in os.listdir(f'{R}/2026-12-11T1228Z/A/lat4/rev'):
    if fn.endswith('.lean'): SRC['Rev4.' + fn[:-5]] = f'{R}/2026-12-11T1228Z/A/lat4/rev/{fn}'
for fn in sorted(os.listdir(HERE)):
    if fn.endswith('.lean'): SRC['Fwd4.' + fn[:-5]] = f'{HERE}/{fn}'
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
targets = sys.argv[1:] or sorted(k for k in SRC if k.startswith('Fwd4.'))
for t in targets: visit(t)
rebuilt = set()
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
    if p.returncode == 200:  # slot 1 busy: wait for slot 2 (two compiles at a time on this 2-core, 7 GB machine)
        p = subprocess.run(['flock', '/tmp/lat-compile-slot2'] + cmd, env=env, capture_output=True, text=True)
    out = '\n'.join(l for l in (p.stdout + p.stderr).splitlines() if 'deprecated' not in l)
    open(f'{W}/{rel}.log', 'w').write(p.stdout + p.stderr)
    rebuilt.add(m)
    ax = [l for l in out.splitlines() if 'depends on axioms' in l]
    bad = [l for l in ax if 'sorryAx' in l or not re.search(r'\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend', l)]
    print(f'{"OK" if p.returncode == 0 else "FAIL"} {m}  ({len(ax)} axioms lines, {len(bad)} non-standard or sorry)', flush=True)
    if p.returncode != 0:
        print('\n'.join(l for l in out.splitlines() if 'error' in l or l.startswith(' '))[:4000]); sys.exit(1)
