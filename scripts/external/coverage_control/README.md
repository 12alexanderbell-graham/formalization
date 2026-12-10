Control for `scripts/external/coverage_check.lean` (run 2026-12-10T0028Z). `bash run.sh [checker.lean]`; exit 0 iff
the checker's COVERAGE lines equal `expected.txt`. Runs in the `list` job of `external.yml` before every line.
Cases and the reason for each: `runs/2026-12-10T0028Z/coverage/README.md` (R1–R14). A checker change that alters an
expected line updates `expected.txt` in the same commit and says why; add a case for every pattern a change targets.
