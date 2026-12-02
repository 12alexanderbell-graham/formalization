#!/usr/bin/env python3
"""Run every Lean-free check of CI on the records as they stand now (run 2026-11-13T0428Z, annex LIV).

Why: run 2026-11-13T0228Z ran the local CI replica (`local_frozen_step.py --trust`), then edited STATE.md in its final
records commit; a status line of that edit used two words ('independent', 'only') that check_status_lines S2 rejects,
so the checked job of its final push a3f99fd fails on prose alone (found by run 0428Z with this script's commands).
The full replica costs ≈ 20 min (StatementDeps, Claims); the Python checks cost ≈ 1 min and read only committed files
and the `.lake/*.jsonl` / `*.tsv` of the last StatementDeps run, which stay valid while no `.lean` file changes.
So: run this after the LAST edit of any record (STATE, FINDINGS, LEDGER, README, registries), before the final push.

It runs, in CI's order: goal_guard, make_packet --check, every `python3` command of lean.yml's trust step, then every
`python3` command of the frozen step with BASE set. All commands run; exit 1 if any fails. It does not replace the
Lean steps: after a `.lean` change, rerun StatementDeps (and Claims) first, or use `local_frozen_step.py --trust`.

Usage: python3 scripts/trust/records_check.py <base-sha>   (base = newest ancestor whose whole CI run was green)
"""
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AUDIT_STEP = "- name: Closed audits stay closed"
# run 2026-12-02T1828Z (annex LIV): the checked job's token step is a bash block, not a python3 command, so this
# replica never ran it; run 2026-12-02T1428Z's final push 8bb89ec passed every local command and failed CI's checked job
# on the word 'axiom' in a module doc (`Checked/Trust/Reading.lean`). The block now runs here verbatim.
TOKEN_STEP = "- name: No sorry / axiom / native_decide in Checked sources"
sys.path.insert(0, str(Path(__file__).resolve().parent))
from local_frozen_step import TRUST_STEP, step_block, step_commands  # noqa: E402


def commands(yml):
    trust = [l.strip() for l in step_block(yml, TRUST_STEP).splitlines() if l.strip().startswith("python3")]
    frozen = [c for c in step_commands(yml) if c.startswith("python3")]
    # run 2026-11-27T1828Z (annex LIV): the work job's audit step also has a Lean-free base-diff rule (check_audits R1,
    # closed run records changed without a LEDGER line naming them); run 1228Z edited run 0628Z's README, no local
    # check ran it, and judge run 46020135102's work job failed on it after 170 min of building
    work = [l.strip() for l in step_block(yml, AUDIT_STEP).splitlines() if l.strip().startswith("python3")]
    # precheck_citations (run 2026-11-13T2028Z): the citation registry rule lives in StatementDeps (Lean); run 1828Z
    # changed FINDINGS.md citations with Python checks only and every push from af2cc09 would have failed the trust step
    token = [step_block(yml, TOKEN_STEP)]
    return (["python3 scripts/goal_guard.py", "python3 validation/make_packet.py --check",
             "python3 scripts/trust/precheck_citations.py"] + token + trust + frozen + work)


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    base = sys.argv[1]
    if not (ROOT / ".lake/meaning.jsonl").exists():
        print("records_check: .lake/meaning.jsonl missing — run `lake env lean scripts/trust/StatementDeps.lean` first")
        return 2
    env = dict(os.environ, BASE=base)
    failed = []
    cmds = commands((ROOT / ".github/workflows/lean.yml").read_text())
    for c in cmds:
        r = subprocess.run(["bash", "-c", c], cwd=ROOT, env=env, capture_output=True, text=True)
        if r.returncode != 0:
            out = (r.stdout + r.stderr).strip().splitlines()
            failed.append(c)
            print(f"FAIL {c}")
            for l in [l for l in out if "error" in l.lower() or "fail" in l.lower() or l.startswith("  ")][:6]:
                print("    " + l[:300])
    print(f"records_check: {len(cmds)} commands, {len(failed)} failed (base {base})")
    # run 2026-11-25T0628Z: run 0428Z passed this with the base of its own earlier push, whose CI run was red; CI's
    # frozen step uses the newest ancestor green on EVERY job, and three faults surfaced only there
    print("records_check: the base must be the newest ancestor whose CI run was green on every job (what CI's "
          "changes job uses), not origin/main and not an earlier push of this run unless its run was green")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
