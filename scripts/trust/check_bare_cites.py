#!/usr/bin/env python3
"""Bare backticked words in STATE.md / FINDINGS.md / STATE_HISTORY.md that CI's records check would read as a citation
of an unregistered Checked theorem (run 2026-12-23T0627Z, annex LIV).

Why: CI's `StatementDeps.lean` (records step) reads every backticked token of STATE.md, FINDINGS.md and STATE_HISTORY.md
without a space as a citation and resolves it by name suffix against every theorem of `Checked`; a resolved theorem
that is not in scripts/trust/headlines.txt fails the strict judge. Records commits carry the skip-ci marker, so the
failure surfaces only at the next Lean commit's judge, a run later: run 2026-12-18T1827Z's `energy` (judge of a0203365,
50575419428) and run 2026-12-23T0427Z's `ident` (a Python function name in a next step; it resolved to
`Checked.FSRev.RIdent.ident`; judge 51259636783, job 158338641341, "checked (strict)" failed). This script mirrors that
rule for bare words (no dot) by source search, in a fraction of a second, so the commit hook can refuse the line
before it is pushed.

  python3 scripts/trust/check_bare_cites.py [--added]   (--added: only lines added in the staged diff)

Mirror, not replacement: it may over-report a "pure" lemma (StatementDeps exempts lemmas whose statement uses no
program definition) and it does not see dotted citations; CI's step stays the judge. Exit 1 on any finding.
"""
import os, re, subprocess, sys

FILES = ["STATE.md", "FINDINGS.md", "STATE_HISTORY.md"]
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([^\s:({\[]+)")


def checked_theorems(root):
    last = {}
    for d, _, fs in os.walk(os.path.join(root, "Checked")):
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.join(d, f)
                for line in open(p, encoding="utf-8", errors="replace"):
                    m = DECL.match(line)
                    if m:
                        last.setdefault(m.group(1).split(".")[-1], []).append(os.path.relpath(p, root))
    return last


def headline_last(root):
    out = set()
    for l in open(os.path.join(root, "scripts/trust/headlines.txt"), encoding="utf-8"):
        l = l.strip()
        if l and not l.startswith("#"):
            out.add(l.split(".")[-1])
    return out


def tokens(text):
    parts = text.split("`")
    for i in range(1, len(parts), 2):
        t = parts[i]
        if t and " " not in t and "\n" not in t:
            yield t


def variants(t):
    m = re.fullmatch(r"([^\[\]]*)\[([^\[\]]*)\]([^\[\]]*)", t)
    return [m.group(1) + m.group(3), m.group(1) + m.group(2) + m.group(3)] if m else [t]


def added_text(root):
    diff = subprocess.run(["git", "diff", "--cached", "-U0", "--no-color", "--", *FILES], capture_output=True,
                          text=True, cwd=root).stdout
    return "\n".join(l[1:] for l in diff.splitlines() if l.startswith("+") and not l.startswith("+++"))


# Run 2026-12-24T0627Z (annex LIV): a DOTTED token whose prefix is a namespace segment anywhere in Checked's
# constant names, and which names no Checked constant, fails CI too ("cite `v.K`: no such constant in Checked
# (namespace v exists)"; judges 51500536965 and 51518687950, job "checked (strict)"): runs 0227Z and 0427Z quoted
# OpenAI's local objects `v.K`, `v.loc` by their binder-prefixed short names. Checked's segments come from
# auto-generated names a source search cannot list, so this mirror flags every dotted token whose first component is a
# one-letter lowercase binder (`v.K`, `x.1`, `y.O`): quote such outside names unbackticked or fully qualified.
BINDER = re.compile(r"[a-z][₀-₉']?\.[^\s]+")


def find(text, thms, heads):
    bad = []
    for t in tokens(text):
        for v in variants(t):
            if BINDER.fullmatch(v) and "/" not in v:
                bad.append(f"dotted `{v}` in a records file starts with a one-letter binder: CI's records step reads it "
                           f"as a citation in a Checked namespace and fails if that namespace segment exists "
                           f"(StatementDeps, 'no such constant in Checked'). Write it without backticks or fully "
                           f"qualified (e.g. OpenAI's v.K, or `Base.V.K`)")
                continue
            if "." in v or "/" in v or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'!?₀-₉]*", v):
                continue
            # StatementDeps errors only on a UNIQUE resolution, and exempts `Checked.Trust.Transcriptions*`
            hits = thms.get(v, [])
            if len(hits) == 1 and v not in heads and not hits[0].startswith("Checked/Trust/Transcriptions"):
                bad.append(f"bare `{v}` in a records file resolves to the Checked theorem in {thms[v][0]}, which is "
                           f"not in scripts/trust/headlines.txt: CI's records step fails on it (StatementDeps). "
                           f"Write it dotted with its owner (e.g. `script.{v}`) or reword; CHECK_BARE_CITES=0 only for a "
                           f"pure lemma StatementDeps exempts")
    return sorted(set(bad))


def main(argv):
    root = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True).stdout.strip() or "."
    thms, heads = checked_theorems(root), headline_last(root)
    if "--selftest" in argv:
        assert find("memoised `ident` here", {"ident": ["x"]}, set()), "control: bare ident must be found"
        assert not find("memoised `check.ident` and `ident x`", {"ident": ["x"]}, set())
        assert not find("`ident`", {"ident": ["x"]}, {"ident"})
        assert not find("`ident`", {"ident": ["x", "y"]}, set()), "ambiguous names do not resolve in CI"
        assert find("OpenAI's `v.K` here", {}, set()), "control: binder-prefixed dotted name must be found"
        assert not find("`Base.V.loc` and `runs/x.md` and v.K", {}, set())
        print("selftest ok"); return 0
    text = added_text(root) if "--added" in argv else "\n".join(
        open(os.path.join(root, f), encoding="utf-8").read() for f in FILES if os.path.exists(os.path.join(root, f)))
    bad = find(text, thms, heads)
    for b in bad:
        print(b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
