#!/usr/bin/env python3
"""Goal guard (run 2026-10-31, after Alexander: "better not lose that, you already lost it maybe thrice").

Fails CI if the program's goal and its "no narrowing" instruction disappear from the files every run
reads, or if a run record (from 2026-10-31T0100Z on) lacks its front-page line
`**THE RESULT:**` (which of the five parts of TARGETS "THE RESULT" the run moved, and how).
Changing this check is an integrity event (annex 39.5); weakening it needs Alexander.
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
errors = []

def need(path, *fragments, head=None):
    p = root / path
    if not p.exists():
        errors.append(f"{path}: missing")
        return
    text = p.read_text(encoding="utf-8")
    if head:
        text = "\n".join(text.splitlines()[:head])
    for f in fragments:
        if f not in text:
            where = f" (first {head} lines)" if head else ""
            errors.append(f"{path}{where}: missing required text: {f!r}")

need("PROMPT.md",
     "## THE GOAL AND THE RESULT",
     "allows scientists to trust AI to do scientific work without outside verification",
     "The result we are building and will publish is that goal achieved, in full",
     "stop narrowing shit down and deciding only part of something is possible",
     head=30)
# a working note never sits in the goal section, and the notes list keeps ten (run 2026-12-18T1427Z, annex LIV): twice a
# run's note landed above "## Standing instructions" (fixed by hand 2026-12-17T1027Z, again 2026-12-18T1427Z) because an
# insert keyed on the first "- **" of the file hits the goal bullets; the goal lines then drift toward the head limit.
_prompt = (root / "PROMPT.md").read_text(encoding="utf-8").splitlines()
_note = re.compile(r"^- \*\*.*\(run 20\d\d-\d\d-\d\dT\d{4}Z")
if "## Standing instructions" in _prompt and "## Working notes (maintained by runs, annex LIV)" in _prompt:
    _si = _prompt.index("## Standing instructions")
    for _k, _l in enumerate(_prompt[:_si]):
        if _note.match(_l):
            errors.append(f"PROMPT.md:{_k + 1}: a working note above '## Standing instructions' (move it to the notes list)")
    _wi = _prompt.index("## Working notes (maintained by runs, annex LIV)")
    _n = sum(1 for _l in _prompt[_wi:] if _note.match(_l))
    if _n > 10:
        errors.append(f"PROMPT.md: {_n} working notes (keep ten; move the oldest to PROMPT_NOTES.md)")
else:
    errors.append("PROMPT.md: missing '## Standing instructions' or '## Working notes' heading")
need("TARGETS.md", "## THE RESULT")
need("governance/02_OPERATIVE_CORE.md", "**The result (Alexander, 2026-10-31):**")
need("STATE.md", "THE RESULT")
# reader-facing hand-written records say that they are unchecked (run 2026-11-04T1428Z; red team H,
# d07, put a false "general ODE solver, already cross-checked by experts" bullet into README.md, which no
# script reads): the banner may not be removed
UNCHECKED = "> **Unchecked prose.** This file is written by hand; no script checks what its sentences claim."
need("README.md", UNCHECKED, head=6)
need("STATE.md", UNCHECKED, head=6)
# the banner names the generated status of record (run 2026-11-18T0228Z, runs/2026-11-18T0228Z/t5/READERS.md: a
# withdrawal line in STATE.md misled 3/3 blind readers while CLAIMS.md said nothing about status)
STATUS_REF = "a headline's status of record is the generated Status line under it in `CLAIMS.md`"
need("README.md", STATUS_REF, head=6)
need("STATE.md", STATUS_REF, head=6)
# the banner sends readers to the paraphrase-free generated page (run 2026-11-18T0828Z, runs/2026-11-18T0828Z/t5/READERS.md:
# readers of the page without docstrings answered as accurately as readers of CLAIMS.md, 0 errors each)
READER_REF = "**Read what a headline claims on `CLAIMS_READER.md`"
need("README.md", READER_REF, head=6)
need("STATE.md", READER_REF, head=6)

for readme in sorted((root / "runs").glob("*/README.md")):
    run_id = readme.parent.name
    if re.fullmatch(r"\d{4}-\d\d-\d\dT\d{4}Z", run_id) and run_id >= "2026-10-31T0100Z":
        if "**THE RESULT:**" not in readme.read_text(encoding="utf-8"):
            errors.append(f"runs/{run_id}/README.md: no '**THE RESULT:**' front-page line")

# a commit that says it removes the LOCK must remove it (run 2026-11-06T2228Z: records commit 1414e21 of run
# 2026-11-06T2028Z said "remove LOCK" but never staged the deletion, so the next run found a lock < 150 min old
# naming a finished run and had to judge from the commit message whether 48.4 applied)
import subprocess
try:
    head_msg = subprocess.run(["git", "log", "-1", "--format=%B"], cwd=root, capture_output=True, text=True).stdout
except OSError:
    head_msg = ""
head_msg = re.sub(r'"[^"\n]*"|“[^”\n]*”', "", head_msg)  # quoted mentions are not claims
# only the records-commit idiom counts: "remove LOCK" as an item of the message (start, or after ; , : or "and"),
# not a sentence about LOCK removal (the commit introducing this rule said "removes the LOCK" and failed it)
if re.search(r"(?im)(?:^|[;,:]\s*|\band\s+)(?:remove|removed)\s+(?:the\s+)?LOCK\b", head_msg) and (root / "LOCK").exists():
    errors.append("LOCK: the HEAD commit message says it removes the LOCK, but LOCK is still in the tree "
                  "(stage the deletion: git rm LOCK)")

if errors:
    print("GOAL GUARD FAILED:\n" + "\n".join("  " + e for e in errors))
    sys.exit(1)
print("goal guard: ok")
