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


def state_shape(errs):
    """Run 2026-12-19T1427Z (annex LIV): run 2026-12-19T1227Z's rewrite of STATE.md's next-step section cut the open
    question above it mid-word ("on the same lean4expo## Exact next step"): the rest of the question to Alexander was
    lost and the heading no longer started a line, so start_run.sh's next-step reader printed nothing and warned
    "names run none". Nothing checked the file's shape, and records commits carry the skip-ci marker, so CI never saw
    it. Now: the sections every run reads are headings at the start of a line, and no heading is glued to text."""
    p = root / "STATE.md"
    if not p.exists():
        return
    lines = p.read_text(encoding="utf-8").splitlines()
    for h in ("## Open questions for Alexander", "## Exact next step"):
        if h not in lines:
            errs.append(f"STATE.md: no line '{h}' (a heading glued to the text before it, or the section was dropped)")
    for k, l in enumerate(lines):
        if re.search(r"[^\s`'\"(#]#{2,3} [A-Z]", l) and not l.lstrip().startswith("#"):
            errs.append(f"STATE.md:{k + 1}: a markdown heading glued to text ({l[max(0, l.find('## ') - 30):][:70]!r}); "
                        "a cut edit? restore the text from git history")
    # Run 2026-12-20T0027Z (annex LIV): two runs in a row sized a next step from the length of a type or the name of a
    # theorem ("large, needs the trace theorem": 35 minutes; "several runs": 45 minutes for O113's non-vacuity), and
    # the next run read the size as a reason to postpone. A next step that calls work large or multi-run must carry the
    # plan it rests on: the fields or hypotheses listed, or a plain-words plan.
    if "## Exact next step" in lines:
        for k in range(lines.index("## Exact next step") + 1, len(lines)):
            l = lines[k]
            if l.startswith("## "):
                break
            if re.search(r"\b(several|many|multiple) runs\b|\bmulti-run\b|\b(too |very )?large\b", l, re.I) \
                    and not re.search(r"plan|field|hypothes", l, re.I):
                errs.append(f"STATE.md:{k + 1}: a next step sized as large or multi-run without the plan it rests on "
                            "(list the fields or hypotheses the claim uses, or give the plain-words plan; PROMPT notes "
                            "of runs 2026-12-19T2227Z and 2026-12-20T0027Z)")


if sys.argv[1:] == ["--state-shape"]:
    _e = []
    state_shape(_e)
    if _e:
        print("STATE SHAPE FAILED:\n" + "\n".join("  " + e for e in _e))
        sys.exit(1)
    print("state shape: ok")
    sys.exit(0)
state_shape(errors)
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
