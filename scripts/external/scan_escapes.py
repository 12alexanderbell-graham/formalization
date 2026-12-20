#!/usr/bin/env python3
"""Scan the import closure of an outside Lean module for trust escapes (external test, standing
instruction 11; run 2026-11-26T1529Z). General: works on any Lake project tree, not only ours.

  python3 scripts/external/scan_escapes.py <project root> <Module.Name> [<Module.Name> ...]

Reports, per file of the closure inside the project (imports that resolve outside it, e.g. Mathlib,
are listed by package and not scanned), every occurrence of:
  sorry                              unfinished proof
  admit                              unfinished proof, or an identifier named `admit` (read the line)
  axiom                              new axiom (kernel accepts it unchecked)
  native_decide / ofReduceBool / Lean.trustCompiler   compiler-trusted evaluation
  implemented_by / extern            runtime code replacing a definition
  unsafe / opaque / partial          definitions the kernel cannot unfold
  set_option debug. / maxRecDepth    kernel or elaborator switches
  macro / elab / syntax / notation   custom syntax (can make a statement read differently than it elaborates)
  #exit                              stops checking the rest of the file
The scan is advisory: the binding checks are `#print axioms` on the headline (only propext,
Classical.choice, Quot.sound) and an independent kernel replay. A hit is a place to read, not a verdict.
Comments and strings are stripped before matching.
"""
import os
import re
import sys
from collections import Counter

PATTERNS = {
    'sorry': r'\bsorry\b',
    # `admit` is also an ordinary identifier (OpenAI's BorderVNP files bind `admit` as a hypothesis name
    # 34 times; run 2026-11-27T0628Z): reported apart, so a `sorry` count is exactly the word `sorry`.
    'admit (tactic or identifier)': r'\badmit\b',
    'axiom': r'^\s*(?:private\s+|protected\s+)?axiom\b',
    'native': r'\bnative_decide\b|\bofReduceBool\b|\btrustCompiler\b',
    'implemented_by': r'\bimplemented_by\b|@\[extern\b|\bextern\b',
    'unsafe/opaque/partial': r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:unsafe|opaque|partial)\b',
    'set_option debug/kernel': r'set_option\s+(?:debug\.|maxRecDepth|backward\.)',
    # Run 2026-12-20T1027Z (annex LIV): a module whose leanchecker cannot finish on the runner (O176: ShaFiniteness,
    # ShaFiniteness.Adelic.CRT, FunctionFieldBSD; 13 GB resident, swap, step limit) was recorded as "checked by the
    # Lean kernel at compile time and by nanoda". That holds only if its source never switches the compile-time
    # kernel off inline (`set_option debug.skipKernelTC true in ...`); replay.sh refused that option only in the
    # lakefile. Reported on its own line, every hit printed by replay.sh, so the claim is read from the log.
    'kernel skip in source': r'\bskipKernelTC\b|\bdebug\.skipKernel',
    'custom syntax': r'^\s*(?:@\[[^\]]*\]\s*)?(?:scoped\s+|local\s+)?(?:macro|elab|syntax|notation|infix|infixl|infixr|prefix|postfix|macro_rules|elab_rules)\b',
    '#exit': r'^\s*#exit\b',
    # Run 2026-11-27T1628Z (annex LIV): OpenAI's KadisonSimilarity challenge runs
    # `run_cmd Lean.modifyEnv fun env => ...` twice. Commands that run meta code at elaboration time can change
    # the environment (`modifyEnv`, `addDeclWithoutChecking` adds a constant the kernel never saw); the
    # independent kernel replays still re-check every declaration, but the scan must point at the place.
    'meta command / environment change': r'^\s*(?:#eval|#eval!|run_cmd|run_elab|run_meta)\b|\bmodifyEnv\b|\baddDeclWithoutChecking\b|^\s*(?:builtin_)?initialize\b',
    # Removing an instance for a declaration changes which instance elaborates it (O58: two challenges elaborate
    # a constant of the same name through different `SupSet` paths); read the line.
    'instance attribute change': r'^\s*attribute\s*\[\s*-\s*instance\b|^\s*attribute\s*\[\s*-',
}


def strip(src):
    """Remove comments (Lean block comments NEST: `/- a /- b -/ c -/` is one comment; a non-nesting
    regex left the tail of a docstring as code and reported its example `axiom` lines, run
    2026-11-26T1529Z, zeta-23 AdditiveCombination.lean) and string literals; keep line numbers."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            if src[i] == '\n':
                out.append('\n')
            i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)


def closure(root, mods):
    seen, ext = {}, Counter()

    def go(m):
        if m in seen:
            return
        p = os.path.join(root, m.replace('.', '/') + '.lean')
        if not os.path.exists(p):
            ext[m.split('.')[0]] += 1
            return
        seen[m] = p
        for line in open(p, encoding='utf-8'):
            mm = re.match(r'\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)', line)
            if mm:
                for x in mm.group(1).split():
                    go(x)
    for m in mods:
        go(m)
    return seen, ext


def main():
    root, mods = sys.argv[1], sys.argv[2:]
    seen, ext = closure(root, mods)
    nlines = 0
    hits = Counter()
    for m, p in sorted(seen.items()):
        src = strip(open(p, encoding='utf-8').read())
        nlines += src.count('\n')
        for i, line in enumerate(src.split('\n'), 1):
            for k, pat in PATTERNS.items():
                if re.search(pat, line):
                    hits[k] += 1
                    print(f'{k}\t{os.path.relpath(p, root)}:{i}\t{line.strip()[:120]}')
    print(f'# closure: {len(seen)} files, {nlines} lines; external packages: {dict(ext)}')
    print('# hits: ' + (', '.join(f'{k} {v}' for k, v in sorted(hits.items())) or 'none'))


if __name__ == '__main__':
    main()
