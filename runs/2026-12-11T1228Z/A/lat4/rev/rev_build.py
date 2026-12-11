#!/usr/bin/env python3
"""Compile the A5 paper-4 reverse-direction modules (run 2026-12-11T1228Z) and what they import (reader A's and B's
readings, run 0228Z's Bridge4Defs, run 2026-12-04T0228Z's StackMachine) into $LATW (default /home/claude/lat-work)
against Anthropic's lattices build at the pin. Usage: rev_build.py [Module ...] (default: everything), import order,
skipping unchanged modules. Adapted from runs/2026-12-11T0828Z/A/lat4/machineB/build_local.py."""
import os, re, subprocess, sys, shutil, filecmp
R = '/home/claude/formalization/runs'
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = {'Readings.Lat4A': f'{R}/2026-12-11T0028Z/A/lat4/A/reading.lean',
       'Readings.Lat4B': f'{R}/2026-12-11T0028Z/A/lat4/B/reading.lean',
       'Closure.Bridge4Defs': f'{R}/2026-12-11T0228Z/A/lat4/bridge/Bridge4Defs.lean',
       'Closure.Bridge4Gauss': f'{R}/2026-12-11T0228Z/A/lat4/bridge/Bridge4Gauss.lean',
       'Closure.Bridge4Regev': f'{R}/2026-12-11T0228Z/A/lat4/bridge/Bridge4Regev.lean',
       'Closure.Bridge4Lambda': f'{R}/2026-12-11T0228Z/A/lat4/bridge/Bridge4Lambda.lean',
       'Rev4.StackMachine': f'{R}/2026-12-04T0228Z/tm2/StackMachine.lean',
       'Rev4.Compose': f'{R}/2026-12-04T0028Z/tm2/Compose.lean'}
for fn in sorted(os.listdir(HERE)):
    if fn.endswith('.lean'): SRC['Rev4.' + fn[:-5]] = f'{HERE}/{fn}'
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
targets = sys.argv[1:] or sorted(SRC)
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
    p = subprocess.run(['flock', '/tmp/lat-compile-slot1', 'lean', '-DautoImplicit=false', f'--root={W}', '-o', olean, lean], env=env,
                       capture_output=True, text=True)
    out = '\n'.join(l for l in (p.stdout + p.stderr).splitlines() if 'deprecated' not in l)
    open(f'{W}/{rel}.log', 'w').write(p.stdout + p.stderr)
    rebuilt.add(m)
    ax = [l for l in out.splitlines() if 'depends on axioms' in l]
    bad = [l for l in ax if 'sorryAx' in l or not re.search(r'\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend', l)]
    print(f'{"OK" if p.returncode == 0 else "FAIL"} {m}  ({len(ax)} axioms lines, {len(bad)} non-standard or sorry)', flush=True)
    if p.returncode != 0:
        print('\n'.join(l for l in out.splitlines() if 'error' in l or l.startswith(' '))[:4000]); sys.exit(1)
