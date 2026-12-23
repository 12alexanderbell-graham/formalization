#!/usr/bin/env python3
"""Carry an outside project's Lean options into the replay's lakefile.toml, per library (replay.sh step 0b).

  lakefile_conf.py <outside source dir> <work dir>
    stdout: the top-level part of the replay lakefile (moreLeanArgs / weakLeanArgs lines, then [leanOptions])
    <work>/outside_libs.toml:      the outside project's own [[lean_lib]] tables (name, roots, globs and that
                                   library's options), in the outside order, srcDir dropped (step 0 copies every
                                   module to the work root)
    <work>/outside_lib_names.txt:  their names, one per line
    <work>/our_lib_options.txt:    options for our own Readings/closure libraries beyond the package's: always empty
                                   since run 2026-12-23T1827Z (they were every outside library option merged)
    stderr: what was read, so the replay log shows the options every module was built with
  Exit 3 (with "FAIL: ...") on any option construct it cannot convert: a dropped option fails only the modules that
  need it, deep in a build, and reads as a defect of the outside proof.

Why (run 2026-12-20T0427Z, annex LIV): step 0b read only `⟨`name, value⟩` pairs from a lakefile.lean, merged every
library's options into the package and ignored moreLeanArgs / weakLeanArgs. Lake gives a module its package's options
plus its own library's (the LAST library whose roots or globs hold the module), so options OpenAI sets for one library
were applied to every module and other ways of passing them were dropped. Replay 50572225556 (OpenAI 25d68c071) built
about 4,900 modules of each line and then failed a few (O-shafin, O-shaav: ShaFiniteness.Bundle.*; O-tatediv,
O-ffbsd: Transcendence.Geo/Deep/MixedTate.*) with "rewrite failed ... not type-correct under the implicit
transparency", modules whose source built at d8a83e95f. Control: scripts/external/replay_header_test.sh.
"""
import os, re, sys

if sys.argv[1:2] == ['--dflags']:
    # Run 2026-12-20T0627Z (annex LIV): `lakefile_conf.py --dflags <stdout of a run> <work>/our_lib_options.txt`
    # prints the options OUR closure/Readings libraries are built with in the replay (the package's [leanOptions]
    # plus every outside library's options merged) as `lean -D` flags, for compile_closure.sh's local compiles.
    def pairs(body):
        out, cur, q = [], '', False
        for ch in body:
            if ch == '"': q = not q
            if ch == ',' and not q: out.append(cur); cur = ''
            else: cur += ch
        out.append(cur)
        return [tuple(x.strip() for x in p.split('=', 1)) for p in out if '=' in p]
    flags, sect = {}, None
    for ln in open(sys.argv[2], encoding='utf-8').read().splitlines():
        s = ln.strip()
        if s.startswith('['): sect = s; continue
        if sect == '[leanOptions]' and '=' in s and not s.startswith('#'):
            k, v = (x.strip() for x in s.split('=', 1)); flags[k.strip('"')] = v.strip('"')
    if os.path.exists(sys.argv[3]):
        m = re.search(r'leanOptions\s*=\s*\{(.*)\}', open(sys.argv[3], encoding='utf-8').read(), flags=re.S)
        for k, v in (pairs(m.group(1)) if m else []):
            flags[k.strip('"')] = v.strip('"')
    print(' '.join(f'-D{k}={v}' for k, v in flags.items()))
    sys.exit(0)

src, work = sys.argv[1], sys.argv[2]
t, l = os.path.join(src, 'lakefile.toml'), os.path.join(src, 'lakefile.lean')
TOP, LIBS, NAMES, LIBOPTS = [], [], [], {}


def fail(msg):
    sys.stderr.write(f'FAIL: {msg} (replay.sh step 0b, lakefile_conf.py)\n'); sys.exit(3)


def key(name):
    # A dotted option name is a hierarchical Lean name: a bare TOML dotted key (run 2026-12-20T0227Z: a quoted key is
    # ONE name component, Lean refused -D«backward.inferInstanceAs.wrap.reuseSubInstances»).
    return name if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*', name) else f'"{name}"'


if os.path.exists(t):
    txt = open(t, encoding='utf-8').read()
    head = re.split(r'^\[', txt, maxsplit=1, flags=re.M)[0]
    for kw in ('moreLeanArgs', 'weakLeanArgs'):
        m = re.search(rf'^{kw}\s*=\s*\[.*?\]\s*$', head, flags=re.M)
        if m:
            TOP.append(m.group(0))
        elif re.search(rf'^{kw}\b', head, flags=re.M):
            fail(f'lakefile.toml sets {kw} in a form not read')
    m = re.search(r'^\[leanOptions\]\s*\n(.*?)(?=^\[|\Z)', txt, flags=re.M | re.S)
    opts = [ln.strip() for ln in m.group(1).splitlines() if '=' in ln and not ln.strip().startswith('#')] if m else []
    # Each [[lean_lib]] table is carried with the fields that decide which modules it holds and how they are built
    # (name, roots, globs, leanOptions, moreLeanArgs, weakLeanArgs, precompileModules); srcDir is dropped (step 0
    # copies every module to the work root). Before run 2026-12-20T0427Z library options of a lakefile.toml were
    # dropped: Anthropic's lattices project sets warningAsError and maxHeartbeats per library, OpenAI's
    # NavierStokesAndEuler sets autoImplicit and warningAsError on its Euler library.
    if re.search(r'^\[lean_lib\.', txt, flags=re.M):
        fail('lakefile.toml has a [lean_lib.<field>] sub-table: not emulated')
    KEEP = ('name', 'roots', 'globs', 'leanOptions', 'moreLeanArgs', 'weakLeanArgs', 'precompileModules')
    for tbl in re.split(r'^(?=\[)', txt, flags=re.M):
        if not tbl.startswith('[[lean_lib]]'): continue
        rows, name = ['[[lean_lib]]'], None
        stmts, cur = [], ''
        for ln in tbl.splitlines()[1:]:  # a value may span lines (a multi-line array): join until brackets balance
            ln = re.sub(r'("(?:[^"\\]|\\.)*")|#.*', lambda m: m.group(1) or '', ln).strip()
            if not ln: continue
            cur = f'{cur} {ln}'.strip()
            bare = re.sub(r'"(?:[^"\\]|\\.)*"', '', cur)
            if bare.count('[') + bare.count('{') == bare.count(']') + bare.count('}'):
                stmts.append(cur); cur = ''
        if cur: fail(f'lakefile.toml [[lean_lib]] value not closed: {cur[:80]!r}')
        for st in stmts:
            k = re.match(r'([A-Za-z_][\w]*)\s*=', st)
            if not k: fail(f'lakefile.toml [[lean_lib]] line not read: {st[:80]!r}')
            if k.group(1) == 'name': name = re.match(r'name\s*=\s*"([^"]+)"', st).group(1)
            if k.group(1) in KEEP: rows.append(st)
            elif k.group(1) not in ('srcDir', 'defaultFacets', 'extraDepTargets', 'nativeFacets', 'buildType',
                                    'backend', 'platformIndependent', 'libName', 'needs', 'plugins', 'dynlibs'):
                fail(f'lakefile.toml [[lean_lib]] field {k.group(1)!r} not emulated')
        if name is None: fail('lakefile.toml [[lean_lib]] without a name')
        LIBS.append('\n'.join(rows)); NAMES.append(name)
        sys.stderr.write(f'outside lakefile.toml: lean_lib {name}: ' + (', '.join(rows[2:]) or '(defaults)') + '\n')
    print('\n'.join(TOP + ['[leanOptions]'] + opts))
    sys.stderr.write('outside lakefile.toml: package leanOptions: ' + (', '.join(opts) or 'none')
                     + ''.join(f'; {x}' for x in TOP) + '\n')
    open(os.path.join(work, 'outside_libs.toml'), 'w').write('\n'.join(LIBS) + ('\n' if LIBS else ''))
    open(os.path.join(work, 'outside_lib_names.txt'), 'w').write('\n'.join(NAMES) + ('\n' if NAMES else ''))
    # our own libraries keep what they had before: a lakefile.toml's library options never reached them
    open(os.path.join(work, 'our_lib_options.txt'), 'w').close()
    sys.exit(0)

if not os.path.exists(l):
    print('[leanOptions]')
    open(os.path.join(work, 'outside_libs.toml'), 'w').close()
    open(os.path.join(work, 'outside_lib_names.txt'), 'w').close()
    open(os.path.join(work, 'our_lib_options.txt'), 'w').close()
    sys.exit(0)

txt = open(l, encoding='utf-8').read()
# strip comments, leaving string literals alone ("--tstack=400000" is an argument, not a comment)
code = re.sub(r'("(?:[^"\\]|\\.)*")|/-.*?-/|--[^\n]*', lambda m: m.group(1) or ' ', txt, flags=re.S)

# top-level blocks: a line in column 0 starts one; indented lines continue it; attribute lines (@[...]) belong to
# the declaration that follows
blocks, attrs, depth = [], '', 0
for line in code.splitlines():
    if not line.strip():
        if blocks: blocks[-1][1].append(line)
        continue
    # a line in column 0 inside an open bracket continues the declaration (`def opts := #[` … `]` at column 0)
    bare = re.sub(r'"(?:[^"\\]|\\.)*"', '', line)
    opened = depth
    depth += bare.count('[') + bare.count('(') + bare.count('{') + bare.count('⟨') \
        - bare.count(']') - bare.count(')') - bare.count('}') - bare.count('⟩')
    if opened > 0 and blocks:
        blocks[-1][1].append(line)
        continue
    if not line[0].isspace():
        if line.startswith('@['):
            a = re.match(r'@\[[^\]]*\]\s*', line).group(0)
            attrs += a
            line = line[len(a):]
            if not line.strip(): continue
        # declaration modifiers do not change the kind (`private def radcomOptions …`)
        mods = re.match(r'((?:(?:private|protected|noncomputable|meta|partial|unsafe)\s+)*)(.*)', line)
        line = mods.group(2)
        blocks.append([line.split()[0] if line.split() else '', [line]])
        attrs = ''
    elif blocks:
        blocks[-1][1].append(line)
blocks = [(kind, '\n'.join(ls)) for kind, ls in blocks]
defs = {}
for kind, body in blocks:
    if kind in ('def', 'abbrev'):
        m = re.match(r'(?:def|abbrev)\s+([\w.«»]+)[^:=]*(?::[^=]*)?:=\s*(.*)', body, flags=re.S)
        if m: defs[m.group(1).strip('«»')] = m.group(2).strip()


def field(body, name):
    """Right-hand side of `name := ...` in a declaration body (up to the next field at the same indentation)."""
    if len(re.findall(rf'(?:^|\n)[ \t]*{name}\s*:=', body)) > 1: fail(f'{name} set twice in one declaration')
    m = re.search(rf'(^|\n)([ \t]*){name}\s*:=\s*(.*?)(?=\n\2[A-Za-z_]\w*\s*:=|\n\S|\Z)', body, flags=re.S)
    return m.group(3).strip() if m else None


def parts(rhs, what, depth=0):
    """Split `a ++ #[...] ++ b` into array literals, resolving identifiers through top-level defs."""
    if depth > 8: fail(f'{what}: definitions nest too deeply')
    out = []
    for p in re.split(r'\+\+', rhs):
        p = p.strip()
        if p.startswith('#[') and p.endswith(']'):
            out.append(p[2:-1])
        elif re.fullmatch(r'[\w.«»]+', p) and p.strip('«»') in defs:
            out += parts(defs[p.strip('«»')], what, depth + 1)
        else:
            fail(f'{what} := {p[:80]!r}: not an array literal or a top-level definition')
    return out


def norm(v):
    v = v.strip()
    m = re.fullmatch(r'\((.*)\s*:\s*\w+\s*\)', v, flags=re.S)
    if m: v = m.group(1).strip()
    m = re.fullmatch(r'(?:\.|LeanOptionValue\.|DataValue\.)of(?:Bool|Nat|String)\s+(.*)', v, flags=re.S)
    if m: v = m.group(1).strip()
    if v in ('true', 'false') or v.isdigit() or re.fullmatch(r'"[^"\\]*"', v): return v
    fail(f'lakefile.lean option value not understood: {v!r}')


SEEN = set()   # every ⟨`name, value⟩ pair read through a field; a pair of the file outside them FAILS (below)


def pairs_of(rhs, what):
    out = []
    for arr in parts(rhs, what):
        items = re.findall(r'⟨\s*`([\w.]+)\s*,\s*([^⟩]+)⟩', arr)
        if re.sub(r'⟨[^⟩]*⟩|,|\s', '', arr): fail(f'{what}: entries not of the form ⟨`name, value⟩')
        SEEN.update((n, v.strip()) for n, v in items)
        out += [(n, norm(v)) for n, v in items]
    return out


def options(body, what):
    rhs = field(body, 'leanOptions')
    opts = pairs_of(rhs, f'{what} leanOptions') if rhs is not None else []
    # moreServerOptions reach only the language server (Lake: LeanLib.serverOptions), never `lake build`: not carried
    # into the build, but named in the log (run 2026-12-20T0427Z: the old step 0b collected every pair of the file
    # and so built every module with options that only the outside project's editor uses)
    rhs = field(body, 'moreServerOptions')
    if rhs is not None:
        srv = pairs_of(rhs, f'{what} moreServerOptions')
        sys.stderr.write(f'outside lakefile.lean: {what} moreServerOptions (language server only, not used by the '
                         f'build): ' + (', '.join(f'{n}={v}' for n, v in srv) or 'none') + '\n')
    elif re.search(r'\bmoreServerOptions\b', body):
        fail(f'{what} sets moreServerOptions in a form not read')
    args = {}
    for kw in ('moreLeanArgs', 'weakLeanArgs'):
        rhs = field(body, kw)
        if rhs is None:
            if re.search(rf'\b{kw}\b', body): fail(f'{what} sets {kw} in a form not read')
            continue
        lits = []
        for arr in parts(rhs, f'{what} {kw}'):
            if re.sub(r'"(?:[^"\\]|\\.)*"|,|\s', '', arr): fail(f'{what} {kw}: entries that are not string literals')
            lits += re.findall(r'"(?:[^"\\]|\\.)*"', arr)
        args[kw] = lits
    if re.search(r'\bleanOptions\b', body) and field(body, 'leanOptions') is None:
        fail(f'{what} sets leanOptions in a form not read')
    return opts, args


def names(arr):
    return re.findall(r'`([\w.«»]+)', arr)


for kind, body in blocks:
    if kind == 'package':
        opts, args = options(body, 'package')
        for kw, lits in args.items():
            if lits: TOP.append(f'{kw} = [{", ".join(lits)}]')
        TOP.append('[leanOptions]')
        TOP += [f'{key(n)} = {v}' for n, v in opts]
        sys.stderr.write('outside lakefile.lean: package leanOptions: '
                         + (', '.join(f'{n}={v}' for n, v in opts) or 'none')
                         + ''.join(f'; {kw} {" ".join(v)}' for kw, v in args.items()) + '\n')
    elif kind == 'lean_lib':
        m = re.match(r'lean_lib\s+(«[^»]+»|[\w.]+)', body)
        if not m: fail(f'lean_lib declaration not read: {body[:80]!r}')
        name = m.group(1).strip('«»')
        opts, args = options(body, f'lean_lib {name}')
        tab = ['[[lean_lib]]', f'name = "{name}"']
        r = field(body, 'roots')
        if r is not None:
            tab.append('roots = [' + ', '.join(f'"{x.strip("«»")}"' for a in parts(r, f'lean_lib {name} roots') for x in names(a)) + ']')
        g = field(body, 'globs')
        if g is not None:
            gl = []
            for a in parts(g, f'lean_lib {name} globs'):
                for item in [x.strip() for x in a.split(',') if x.strip()]:
                    # `.one `X`, `.submodules `X`, `.andSubmodules `X` (optionally `Glob.`), a bare `X, and Lake's glob
                    # literals `X.+ (submodules) and `X.* (X and its submodules) (Lake/Config/Glob.lean)
                    mm = re.fullmatch(r'(?:Glob)?\.?(one|submodules|andSubmodules)?\s*`([\w.«»]+?)(\.[+*])?', item)
                    if not mm or (mm.group(1) and mm.group(3)): fail(f'lean_lib {name} globs: {item!r} not read')
                    suffix = mm.group(3) or {'submodules': '.+', 'andSubmodules': '.*'}.get(mm.group(1) or 'one', '')
                    gl.append(f'"{mm.group(2).strip("«»")}{suffix}"')
            tab.append('globs = [' + ', '.join(gl) + ']')
        for kw, lits in args.items():
            if lits: tab.append(f'{kw} = [{", ".join(lits)}]')
        if opts:
            tab.append('leanOptions = { ' + ', '.join(f'{key(n)} = {v}' for n, v in opts) + ' }')
            for n, v in opts: LIBOPTS.setdefault(n, v)
        LIBS.append('\n'.join(tab))
        NAMES.append(name)
        sys.stderr.write(f'outside lakefile.lean: lean_lib {name}: ' + ', '.join(x for x in tab[2:]) + '\n'
                         if len(tab) > 2 else f'outside lakefile.lean: lean_lib {name} (defaults)\n')
def _decl(k, b):
    m = re.match(r'\S+\s+(«[^»]+»|[\w.]+)', b)
    flds = sorted(set(re.findall(r'(?m)^[ \t]+([A-Za-z_]\w*)\s*:=', b)))
    return f"{k} {m.group(1) if m else ''} [{' '.join(flds)}]"
sys.stderr.write('outside lakefile.lean: top-level declarations: '
                 + ', '.join(_decl(k, b) for k, b in blocks if k not in ('import', 'open')) + '\n')
stray = {pr for pr in ((n, v.strip()) for n, v in re.findall(r'⟨\s*`([\w.]+)\s*,\s*([^⟩]+)⟩', code))} - SEEN
if stray:
    fail('lakefile.lean has option pairs outside every leanOptions / moreServerOptions field read: '
         + ', '.join(sorted(f'{n}={v}' for n, v in stray)))
if '[leanOptions]' not in TOP:
    TOP.append('[leanOptions]')
print('\n'.join(TOP))
open(os.path.join(work, 'outside_libs.toml'), 'w').write('\n'.join(LIBS) + ('\n' if LIBS else ''))
open(os.path.join(work, 'outside_lib_names.txt'), 'w').write('\n'.join(NAMES) + ('\n' if NAMES else ''))
# Run 2026-12-23T1827Z (annex LIV): our own libraries (Readings, closures) get the package's [leanOptions] only, as
# Lake gives any library with no options of its own; they no longer get every outside library's options merged in.
# Why: at OpenAI 25d68c071 the merge put RADCOM's `backward.isDefEq.respectTransparency = false` and
# `backward.inferInstanceAs.wrap.reuseSubInstances = false` on every reading and closure, options OpenAI sets for one
# library to keep Lean 4.32 behaviour. A blind reading compiled by its reader and by pin_compile.sh with the package
# options only (TateDivisorsSurface reader B) then failed in CI ("Readings/TateB.lean:202:4: No goals to be solved",
# coverage 51371811361 and 51297280415's successor), so every O-tatediv-b coverage run failed before any closure was
# judged, and every closure was judged under options its local compile never used. A library's options are not part
# of what a reading or a closure means; the merged dict is still logged (stderr) and kept out of the build.
if LIBOPTS:
    sys.stderr.write('outside library options NOT given to our libraries (Lake: package options only): '
                     + ', '.join(f'{key(n)} = {v}' for n, v in LIBOPTS.items()) + '\n')
open(os.path.join(work, 'our_lib_options.txt'), 'w').close()
