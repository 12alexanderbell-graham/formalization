#!/usr/bin/env python3
"""Check a commit message before committing (run 2026-11-18T1828Z, annex LIV; see LEDGER).

Why: GitHub skips every workflow of a push whose head commit message contains a skip token
ANYWHERE in it, even inside a quotation. Run 2026-11-18T1628Z's final commit 1473ec0 described the
new PROMPT note "intermediate pushes [skip ci]" in its message, so the promotion of
`bonnor_ebert_count` was pushed with no CI run at all and nobody noticed until the next run.

Usage:
  python3 scripts/check_commit_msg.py --final <message file>   # a push that must run CI: no skip token
  python3 scripts/check_commit_msg.py --skip  <message file>   # an intermediate push: exactly the token
  python3 scripts/check_commit_msg.py --selftest
Exit 0 when the message is right for its kind, 1 otherwise.

--final also checks the index (run 2026-11-19T1828Z, annex LIV): run it AFTER `git add`. It fails when a
tracked file has unstaged changes or nothing is staged. Why: that run's final commit 88d46d6 carried only
the LOCK removal, because one `git add` naming the already removed LOCK aborted the whole add and the
commit ran anyway; the relock, TRUST_MAP and every record went out one commit later and the CI run of
88d46d6 had to be cancelled. CHECK_COMMIT_MSG_NO_INDEX=1 skips this part (message-only check).
"""
import os
import re
import subprocess
import sys

# GitHub's documented skip tokens (case-insensitive), plus the trailer form.
TOKENS = re.compile(
    r"\[\s*(skip ci|ci skip|no ci|skip actions|actions skip)\s*\]|^skip-checks:\s*true\s*$",
    re.IGNORECASE | re.MULTILINE,
)


def check(kind: str, text: str) -> list[str]:
    hits = [m.group(0) for m in TOKENS.finditer(text)]
    if kind == "final" and hits:
        return [f"skip token {h!r} in a message that must run CI: GitHub would skip the whole run "
                f"(write 'skip-ci marker' or similar instead)" for h in hits]
    if kind == "skip" and not hits:
        return ["no skip token in an intermediate commit: this push would cancel pending CI jobs"]
    return []


def selftest() -> int:
    cases = [
        ("final", "Run X final: records\n\nCo-Authored-By: a", True),
        ("final", "Run X final: PROMPT notes (intermediate pushes [skip ci]; …)", False),
        ("final", "Run X final: notes [CI Skip] here", False),
        ("final", "Run X final\n\nskip-checks: true\n", False),
        ("final", "Run X final: intermediate pushes carry the skip-ci marker", True),
        ("skip", "Run X: take LOCK [skip ci]", True),
        ("skip", "Run X: take LOCK", False),
    ]
    bad = 0
    for kind, text, ok in cases:
        got = not check(kind, text)
        if got != ok:
            print(f"selftest FAILED: {kind} {text!r}: expected {'pass' if ok else 'fail'}")
            bad += 1
    print(f"selftest: {len(cases) - bad}/{len(cases)} controls behave")
    return 1 if bad else 0


def index_errors() -> list[str]:
    """A final commit carries the whole work: nothing unstaged in tracked files, something staged."""
    errs = []
    unstaged = subprocess.run(["git", "diff", "--name-only"], capture_output=True, text=True)
    if unstaged.returncode != 0:
        return [f"git diff failed: {unstaged.stderr.strip()}"]
    if unstaged.stdout.strip():
        errs.append("final commit: tracked files with unstaged changes (git add them first): "
                    + ", ".join(unstaged.stdout.split()[:10]))
    staged = subprocess.run(["git", "diff", "--cached", "--quiet"])
    if staged.returncode == 0:
        errs.append("final commit: nothing staged")
    return errs


# run 2026-12-17T1027Z (annex LIV): STATE_HISTORY.md (STATE.md's older content, moved verbatim) is scanned too
SCANNED = re.compile(r"^(STATE\.md|STATE_HISTORY\.md|README\.md|BLUEPRINT\.md|runs/[^/]+/README\.md)$")


def mention_errors() -> list[str]:
    """Run 2026-11-25T0228Z (annex LIV): run 2026-11-25T0028Z ran records_check, then rewrote its run README's front
    page, which named two headlines in words outside the mention vocabulary; the checked job of its final push failed
    on check_headline_mentions.py alone, and the PROVED reading of a promotion waited another run. So a final commit
    that stages STATE.md, README.md, BLUEPRINT.md or a run README reruns that check (about a minute) against
    origin/main (every line new since the last push), with the stale-status part off (it needs the green base;
    records_check.py runs it). CHECK_COMMIT_MSG_NO_MENTIONS=1 skips it."""
    if os.environ.get("CHECK_COMMIT_MSG_NO_MENTIONS") == "1":
        return []
    staged = subprocess.run(["git", "diff", "--cached", "--name-only"], capture_output=True, text=True).stdout.split()
    if not any(SCANNED.match(p) for p in staged):
        return []
    base = green_base() or "origin/main"
    r = subprocess.run([sys.executable, "scripts/trust/check_headline_mentions.py", "--base", base,
                        "--no-stale"], capture_output=True, text=True,
                       cwd=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if r.returncode == 0:
        return []
    return [f"final commit: check_headline_mentions.py fails on lines new since {base[:12]} (CI's frozen step would "
            "fail):"] + ["  " + l for l in r.stdout.splitlines() if ": M" in l][:12]


def green_base() -> str | None:
    """Run 2026-12-05T0028Z (annex LIV): CI checks headline mentions on lines new since the newest GREEN ancestor
    (scripts/ci_changes.py), this hook checked lines new since origin/main. After one red final push the two differ:
    run 2026-12-04T2228Z's final push failed on STATE.md's "Previous update" line (the previous "Last updated" line
    with a new prefix, so a new line since the green base e583b9e9) and run 2026-12-05T0028Z's hook passed the same
    kind of line. So the hook now uses CI's base when `gh` can read the green runs of lean.yml (else origin/main)."""
    try:
        out = subprocess.run(["gh", "api", "repos/{owner}/{repo}/actions/workflows/lean.yml/runs?status=success&per_page=100",
                              "--jq", ".workflow_runs[].head_sha"], capture_output=True, text=True, timeout=60)
        green = set(out.stdout.split()) if out.returncode == 0 else set()
        if not green:
            return None
        revs = subprocess.run(["git", "rev-list", "--max-count=3000", "HEAD"], capture_output=True, text=True).stdout
        for sha in revs.split():
            if sha in green:
                return sha
    except (OSError, subprocess.SubprocessError):
        return None
    return None


def claims_fresh_errors() -> list[str]:
    """Run 2026-11-25T0628Z (annex LIV): runs 2026-11-20T1628Z and 2026-11-25T0428Z edited a registry that Claims.lean
    prints after their last Claims run; the committed CLAIMS.md was stale and the checked job failed after the push.
    A final commit reruns check_claims_fresh.py (seconds, pure Python) on the tree."""
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    r = subprocess.run([sys.executable, "scripts/trust/check_claims_fresh.py"], capture_output=True, text=True, cwd=root)
    if r.returncode == 0:
        return []
    return ["final commit: check_claims_fresh.py fails (regenerate with `lake env lean scripts/trust/Claims.lean`):"] + \
        ["  " + l for l in r.stdout.splitlines()][:12]


REPLAY_PATHS = re.compile(r"^(validation/external_replays\.txt|scripts/external/.+|\.github/workflows/external\.yml)$")


def full_replay_errors() -> list[str]:
    """Run 2026-12-03T1428Z (annex LIV): a push whose head commit has no skip token and touches the manifest, a
    replay script or external.yml starts external.yml's push trigger, which replays EVERY manifest line (207 lines
    then, about 1000 jobs at six at a time), holds the runners for many hours and evicts the judge's lake cache
    (PROMPT working note of run 2026-11-27T1428Z). Run 2026-12-03T1228Z's commit 11787e95 (applying a manifest
    line, then dispatching the targeted replay by hand) did exactly that: run 47140047303, push-triggered, queued
    behind its own targeted dispatch. The note alone did not stop it, so a final commit that stages such a path is
    refused; commit those files with the skip-ci marker and dispatch `only: <line>`.
    CHECK_COMMIT_MSG_FULL_REPLAY=1 allows it when a full re-replay is meant."""
    if os.environ.get("CHECK_COMMIT_MSG_FULL_REPLAY") == "1":
        return []
    staged = subprocess.run(["git", "diff", "--cached", "--name-only"], capture_output=True, text=True).stdout.split()
    # Run 2026-12-20T1227Z (annex LIV): GitHub applies the push trigger's path filter to the WHOLE push, and the skip
    # token only to the head commit. That run committed scripts/external/* with the marker, then a final commit
    # without it, and pushed both together: external.yml started on every manifest line (run 50634182428, cancelled
    # while its list job was still queued). So the unpushed commits count too.
    unpushed = subprocess.run(["git", "diff", "--name-only", "@{upstream}...HEAD"], capture_output=True,
                              text=True).stdout.split()
    hit = [p for p in dict.fromkeys(staged + unpushed) if REPLAY_PATHS.match(p)]
    if not hit:
        return []
    return ["final commit stages (or follows unpushed commits that change) " + ", ".join(hit[:5]) + ": without the "
            "skip-ci marker this push replays every external manifest line (external.yml push trigger; the path "
            "filter sees the whole push). Push those commits first, then make this one, or commit with the marker "
            "and dispatch `only: <line>`; CHECK_COMMIT_MSG_FULL_REPLAY=1 if a full re-replay is meant."]


def auditor_notice(text: str) -> None:
    """Run 2026-12-11T1628Z (annex LIV): an auditor run (48.4) read the LOCK at 16:28Z, took the holder's STATE next
    step (reader A's Corollary 8.3), and dispatched two writers at 16:44Z; the holder had been doing that step since
    before 16:33Z and wrote "auditors please not redo it" into its LOCK now-line at 16:40Z. The auditor's 16:42Z pull
    brought that line in, but nothing showed it. Every "(auditor)" commit now fetches origin and prints the holder's
    LOCK now-line and its last hour of commits (heartbeats excluded) on stderr. It never blocks a commit."""
    if "(auditor)" not in text:
        return
    def git(*a: str) -> str:
        try:
            return subprocess.run(["git", *a], capture_output=True, text=True, timeout=30).stdout
        except Exception:
            return ""
    git("fetch", "-q", "origin", "main")
    lock = git("show", "origin/main:LOCK")
    out = sys.stderr
    if not lock.strip():
        print("AUDITOR NOTICE: origin/main has no LOCK (the holder released it: re-read 48.4)", file=out)
        return
    now = [l for l in lock.splitlines() if l.startswith("Now:")]
    holder = re.search(r"Run (20\d\d-\d\d-\d\dT\d{4}Z)", lock)
    print("AUDITOR NOTICE: LOCK " + (now[0] if now else "(no Now: line)"), file=out)
    if holder:
        log = git("log", "origin/main", "--since=60.minutes", "--format=%h %ad %s", "--date=format:%H:%M",
                  f"--grep=Run {holder.group(1)}")
        for l in log.splitlines():
            if "heartbeat" not in l:
                print("AUDITOR NOTICE: holder commit " + l[:200], file=out)


def conflict_marker_errors() -> list[str]:
    """Run 2026-12-11T1828Z (annex LIV): a `git pull --rebase --autostash` whose stash re-application conflicted left
    `<<<<<<< Updated upstream` / `>>>>>>> Stashed changes` in CHANGELOG.md, and the release commit pushed them (a
    concurrent auditor had appended to the same file). Refuse any commit that stages a line starting with a conflict
    marker."""
    diff = subprocess.run(["git", "diff", "--cached", "-U0", "--no-color"], capture_output=True, text=True).stdout
    bad, cur = [], None
    for line in diff.splitlines():
        if line.startswith("+++ "):
            cur = line[6:] if line.startswith("+++ b/") else line[4:]
        elif line.startswith("+") and line[1:].startswith(("<<<<<<< ", ">>>>>>> ", "=======")) and \
                (line[1:8] != "=======" or line[1:].strip() == "======="):
            bad.append(f"conflict marker staged in {cur}: {line[1:60]}")
    return bad


def state_shape_errors() -> list[str]:
    """Run 2026-12-19T1427Z (annex LIV): records commits carry the skip-ci marker, so CI's goal guard never saw run
    2026-12-19T1227Z's cut STATE.md (an open question truncated mid-word, the next-step heading glued to it). Any
    commit that stages STATE.md runs goal_guard.py --state-shape (milliseconds)."""
    staged = subprocess.run(["git", "diff", "--cached", "--name-only"], capture_output=True, text=True).stdout.split()
    if "STATE.md" not in staged:
        return []
    r = subprocess.run([sys.executable, "scripts/goal_guard.py", "--state-shape"], capture_output=True, text=True)
    return [] if r.returncode == 0 else [r.stdout.strip()]


def bare_cite_errors() -> list[str]:
    """Run 2026-12-23T0627Z (annex LIV): a bare backticked word in a records file that names exactly one unregistered
    Checked theorem fails CI's records step (StatementDeps), but records commits skip CI, so it surfaced a run later
    (`energy` 2026-12-20, `ident` 2026-12-23: judge 51259636783 "checked (strict)" failed). Lines added to STATE.md,
    FINDINGS.md or STATE_HISTORY.md are checked here (scripts/trust/check_bare_cites.py --added, under a second)."""
    if os.environ.get("CHECK_BARE_CITES") == "0":
        return []
    staged = subprocess.run(["git", "diff", "--cached", "--name-only"], capture_output=True, text=True).stdout.split()
    if not any(f in staged for f in ("STATE.md", "FINDINGS.md", "STATE_HISTORY.md")):
        return []
    r = subprocess.run([sys.executable, "scripts/trust/check_bare_cites.py", "--added"], capture_output=True, text=True)
    return [] if r.returncode == 0 else r.stdout.strip().splitlines()


def main(argv: list[str]) -> int:
    if argv[1:] == ["--selftest"]:
        return selftest()
    if len(argv) != 3 or argv[1] not in ("--final", "--skip"):
        print(__doc__)
        return 2
    with open(argv[2], encoding="utf-8") as f:
        text = f.read()
    errs = check(argv[1][2:], text)
    if os.environ.get("CHECK_COMMIT_MSG_NO_INDEX") != "1":
        errs += conflict_marker_errors()
        errs += state_shape_errors()
        errs += bare_cite_errors()
    auditor_notice(text)
    if argv[1] == "--final" and os.environ.get("CHECK_COMMIT_MSG_NO_INDEX") != "1":
        errs += index_errors()
        errs += mention_errors()
        errs += claims_fresh_errors()
        errs += full_replay_errors()
    # Run 2026-11-27T1228Z (annex LIV): the external-test run pushes only intermediate commits (skip token), so lines
    # it wrote in its run README ("withdrawn", a level-1 heading over a document that names refuted statements) were
    # never checked until another run's final push, whose CI they would have failed. Intermediate commits that stage a
    # scanned record now run the same mention check.
    if argv[1] == "--skip" and os.environ.get("CHECK_COMMIT_MSG_NO_INDEX") != "1":
        errs += mention_errors()
    for e in errs:
        print(e)
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
