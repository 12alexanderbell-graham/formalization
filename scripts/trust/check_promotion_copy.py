#!/usr/bin/env python3
"""Pre-relock check for modules copied from Work into Checked (run 2026-12-02T1028Z, annex LIV; see LEDGER).

Why: run 2026-12-02T1028Z promoted the H2+ freeze by copying twenty `Work/Quantum` modules to `Checked/Quantum`.
Three facts about the copies surfaced only after a full build + StatementDeps relock + Claims cycle (about
45 minutes each on two cores), one per cycle:
  1. StatementDeps: STATE.md / FINDINGS.md cited theorems by backticked names (`freeze_iff_blind`,
     `FrobCert.freeze_of_radial_flows`, ...) that had been Work names and now resolved to non-headline Checked
     theorems; and a one-letter field `r` of a Prop structure resolved every backticked `r` in STATE.md.
  2. check_prose rule 7: module docs of Checked files may name a decimal or fraction only if it is a literal of a
     headline stated in that file; Work docs routinely carry route numbers (the first cycle reported one module,
     the second another; this script lists all at once).
Both are decidable from the sources in seconds, before any Lean runs.

Usage:  python3 scripts/trust/check_promotion_copy.py Checked/Quantum/*.lean
Exit 1 when anything is reported. Not a CI check (CI's own checks are binding); an authoring aid for promotions.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/trust"))
import check_prose as P  # noqa: E402

DECL = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:(]+)")
STRUCT = re.compile(r"(?ms)^structure\s+(\S+)[^\n]*?:\s*Prop\s+where\n(.*?)(?=^\S|\Z)")
FIELD = re.compile(r"(?m)^  ([^\s:]+)\s*:")


def main(files):
    heads = {l.strip().split(".")[-1] for l in (ROOT / "scripts/trust/headlines.txt").read_text().splitlines()
             if l.strip() and not l.startswith("#")}
    # run 2026-12-17T1027Z (annex LIV): STATE_HISTORY.md holds STATE.md's older content, moved verbatim
    records = "\n".join((ROOT / f).read_text(encoding="utf-8") for f in ("STATE.md", "STATE_HISTORY.md", "FINDINGS.md"))
    cited = set(re.findall(r"`([^`\s]+)`", records))
    problems = []
    for f in files:
        p = Path(f)
        src = p.read_text(encoding="utf-8")
        ns = re.search(r"(?m)^namespace\s+(\S+)", src)
        ns = ns.group(1) if ns else ""
        # rule 7 of check_prose: numbers in module docs (no headline literal is excused here: run check_prose for that)
        docs = re.findall(r"/-!(.*?)-/", src, re.S)
        toks = [m.group(1) + m.group(2) for m in P.NUM.finditer(P.strip_code_names("\n".join(docs)))]
        if toks:
            problems.append(f"{f}: module doc numbers {toks} (check_prose rule 7: allowed only if literals of a headline of this file)")
        # theorems (and Prop-structure fields, which are theorems) that a backticked name in STATE/FINDINGS resolves to
        names = set(DECL.findall(src))
        for sm in STRUCT.finditer(src):
            names |= {sm.group(1) + "." + fl for fl in FIELD.findall(sm.group(2))}
        for n in sorted(names):
            if n.split(".")[-1] in heads:
                continue
            full = f"{ns}.{n}" if ns else n
            hits = sorted(c for c in cited if full == c or full.endswith("." + c))
            if hits:
                problems.append(f"{f}: theorem {full} is cited in STATE.md/STATE_HISTORY.md/FINDINGS.md as {hits} "
                                f"(StatementDeps: a cited Checked theorem must be a headline; cite a file path, or rename)")
    for x in problems:
        print(x)
    print(f"check_promotion_copy: {len(files)} files, {len(problems)} problem(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
