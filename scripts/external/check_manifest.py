#!/usr/bin/env python3
"""Lint validation/external_replays.txt (run 2026-12-03T0028Z, annex LIV).

  python3 scripts/external/check_manifest.py [manifest]

Why: run 2026-12-03T0028Z named a new family's readings `Readings.hyperbolic`, a module name O52's line already used
for other readings (it was caught by hand before dispatch). Lines are replayed in separate jobs, so the replay itself
would not notice, but `drift.yml` selects readings by module name (`only: Readings.<x>`) and the records cite modules
by name: one name for two files makes a drift report or a citation ambiguous. Checked here, for every line:
  * exactly eight ' | '-separated fields, a unique line name;
  * every extra file `Mod=path` exists (`@Module` entries name outside challenge modules and are skipped) and is a .lean file;
  * a module name (Readings.*, Closure.*, ...) maps to ONE path across the whole manifest (the same path on several
    lines is fine: lines that share a closure).
Exit 1 with the offending lines on any violation. Run by external.yml's list job before any replay starts.
"""
import os
import re
import sys


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else 'validation/external_replays.txt'
    root = os.path.dirname(os.path.dirname(os.path.abspath(path)))
    errs, names, mods = [], {}, {}
    for n, line in enumerate(open(path, encoding='utf-8'), 1):
        if line.startswith('#') or not line.strip():
            continue
        f = [x.strip() for x in line.rstrip('\n').split('|')]
        if len(f) not in (7, 8):
            errs.append(f'line {n}: {len(f)} fields (want 8)')
            continue
        name = f[0]
        if name in names:
            errs.append(f'line {n}: name {name} already on line {names[name]}')
        names[name] = n
        extra = f[7] if len(f) == 8 else ''
        for e in extra.split():
            if e.startswith('@'):  # an extra challenge module of the outside project (replay.sh), no file here
                continue
            if '=' not in e:
                errs.append(f'line {n} ({name}): extra entry without Mod=path: {e}')
                continue
            mod, p = e.split('=', 1)
            if not p.endswith('.lean') or not os.path.isfile(os.path.join(root, p)):
                errs.append(f'line {n} ({name}): {mod}: missing file {p}')
            if mod in mods and mods[mod][0] != p:
                errs.append(f'line {n} ({name}): module {mod} = {p}, but line {mods[mod][1]} maps it to {mods[mod][0]}')
            mods.setdefault(mod, (p, n))
        # Run 2026-12-05T0228Z (annex LIV): line O-mcgap-c imported ComparatorChallenges.UniqueGamesTheorem through
        # Closure.UniqueGamesTheorem without listing it as @ComparatorChallenges.UniqueGamesTheorem; replay.sh copies
        # only the solution closure, the line's challenge and @-listed outside modules, so the build failed after
        # 20 minutes (47473717899). Every import of an extra file under the challenge's root (e.g. ComparatorChallenges)
        # must be the line's challenge or @-listed.
        croot = f[5].split('.')[0]
        given = {f[5]} | {e[1:] for e in extra.split() if e.startswith('@')}
        for e in extra.split():
            if e.startswith('@') or '=' not in e:
                continue
            fp = os.path.join(root, e.split('=', 1)[1])
            if not os.path.isfile(fp):
                continue
            for ln in open(fp, encoding='utf-8'):
                m = re.match(r'\s*import\s+(\S+)', ln)
                if m and m.group(1).split('.')[0] == croot and m.group(1) not in given:
                    errs.append(f'line {n} ({name}): {e.split("=", 1)[0]} imports {m.group(1)}, '
                                f'neither the challenge nor listed as @{m.group(1)}')
                    given.add(m.group(1))
        # Run 2026-12-11T1428Z (annex LIV): Machine4.OneTapeB (run 0428Z) and Rev4.SimMachine (run 1228Z) both said
        # `deriving instance DecidableEq for Move` for reader A's `Move`; each adds `ReaderLat4A.Move.ofNat`, so the
        # Corollary 1.4 closure, which imports both chains, failed with "environment already contains" (found locally
        # before the replay did). The same `deriving instance … for T` in two extra files of one line is a clash for
        # any module that imports both: write a named instance instead.
        der = {}
        for e in extra.split():
            if e.startswith('@') or '=' not in e:
                continue
            fp = os.path.join(root, e.split('=', 1)[1])
            if not os.path.isfile(fp):
                continue
            for ln in open(fp, encoding='utf-8'):
                m = re.match(r'\s*deriving\s+instance\s+(.+?)\s+for\s+(.+?)\s*$', ln)
                if not m:
                    continue
                for cls in m.group(1).split(','):
                    for ty in m.group(2).split(','):
                        key = (cls.strip(), ty.strip())
                        if key in der and der[key] != e.split('=', 1)[0]:
                            errs.append(f'line {n} ({name}): `deriving instance {key[0]} for {key[1]}` in both '
                                        f'{der[key]} and {e.split("=", 1)[0]}: an importer of both fails; use a named '
                                        f'instance')
                        der.setdefault(key, e.split('=', 1)[0])
    # Run 2026-12-25T1027Z (annex LIV): validation/coverage_tools.txt marks Readings modules a line imports only as
    # tools (their claims are not counted on that line). An entry is valid only if the module is a Readings extra of
    # that line AND an unmarked Readings extra of some line with a DIFFERENT challenge module (where it is counted),
    # so a line can never mark its own reading as a tool to raise its count.
    tpath = os.path.join(root, 'validation', 'coverage_tools.txt')
    if os.path.isfile(tpath):
        rows, chal = {}, {}
        for line in open(path, encoding='utf-8'):
            if line.startswith('#') or not line.strip():
                continue
            f = [x.strip() for x in line.rstrip('\n').split('|')]
            if len(f) < 7:
                continue
            chal[f[0]] = f[5]
            rows[f[0]] = {e.split('=', 1)[0] for e in (f[7] if len(f) == 8 else '').split() if e.startswith('Readings.')}
        marked = set()
        for line in open(tpath, encoding='utf-8'):
            t = [x.strip() for x in line.rstrip('\n').split(' | ')]
            if not line.startswith('#') and len(t) >= 2:
                marked.add((t[0], t[1]))
        for k, line in enumerate(open(tpath, encoding='utf-8'), 1):
            if line.startswith('#') or not line.strip():
                continue
            t = [x.strip() for x in line.rstrip('\n').split(' | ')]
            if len(t) != 3 or not t[2]:
                errs.append(f'coverage_tools.txt line {k}: want "line | Readings module | why"')
                continue
            ln, mod = t[0], t[1]
            if ln not in rows:
                errs.append(f'coverage_tools.txt line {k}: no manifest line {ln}')
            elif mod not in rows[ln]:
                errs.append(f'coverage_tools.txt line {k}: {mod} is not a Readings extra of {ln}')
            elif not any(mod in r and chal[o] != chal[ln] and (o, mod) not in marked for o, r in rows.items()):
                errs.append(f'coverage_tools.txt line {k}: {mod} is a reading of no line with another challenge than '
                            f'{chal[ln]}: a line cannot mark its own reading as a tool')
    if errs:
        print('\n'.join(errs))
        print(f'check_manifest: {len(errs)} problem(s)')
        sys.exit(1)
    print(f'check_manifest: {len(names)} lines, {len(mods)} extra modules, OK')


if __name__ == '__main__':
    main()
