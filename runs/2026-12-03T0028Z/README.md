# Run 2026-12-03T0028Z

(in progress; written as the run proceeds)

## Start
- 00:28Z. Session clone at origin/main 3f521cd, no LOCK, no EXTERNAL_LOCK (run 2228Z released both). Both taken by this run.
- Env: repo ok (add_repo not exposed; session clone present).
- Judge build of 4381b45 (artifact 15656250896 of run 46964275259) restored by streaming; `lake build Checked` 3905 jobs, success. openai/math cloned at the pin 3344da5 to /home/claude/ext/openai-math.
- CI: lost leanchecker shards (runner shutdown, exit 143) re-run: O-tracelower 2 (job 143841620380), O-triangularenergy 2 (143832506099); `rerun_seq.sh` waiting on runs 46927633272 (T2-zeta23 4, O-plane5 4) and 46937776740.

## Bottleneck (and what a yes/no changes)
- External (top priority, PROMPT 11): O122 (FreeIsing) had 10 of 13 readings closed only modulo the uniqueness of the d-regular tree and the free-product normal form, both missing in Mathlib. Yes → O122's closures hold with no hypothesis and the general tree lemma is available to any outside result on regular trees; no → O122 stays NOT DONE on two named Mathlib gaps.
