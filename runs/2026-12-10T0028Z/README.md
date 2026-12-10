Finished (locks released at the end; the coverage sweep continues on CI).

# Run 2026-12-10T0028Z

Role: scheduled; lock holder from 00:29Z (`LOCK` and `EXTERNAL_LOCK`, both free since 38500b6c).

**THE RESULT:** part 3 (the gates on AI science the program did not make). The statement-level coverage gate of run 2228Z, the check that decides whether a blind reading is proved from OpenAI's frozen statement, was attacked twice (a control written here, then a fresh red-team subagent) and found unsound in six ways, three of which no other judge of the replay catches; all are fixed, the control (18 lines) now runs in CI before every dispatch, the gate runs on lines it could not run on, and a coverage re-check of every DONE line (135 manifest lines) is running on CI.

**What can a scientist now trust without checking it themselves, that they could not before?** That "closed" in a coverage count means proved from the frozen statement. Until this run the Lean gate also counted as closed: (1) a claim `C` from any `X ↔ C`, X not frozen (O-diluted-abc: `B_iff_C : B_Stmt ↔ C_Stmt` "closed" reader C); (2) a claim stated for every universe from a closure proved at `Type 0` only; (3) a claim from a closure that assumes a sorry'd, non-target theorem of the challenge; and, found by the red team (`redteam/`): (4) a claim for every `Sort u` from a closure at `Sort (max 1 v)` (a postponed universe constraint silently dropped; the claim was false at u = 0), (5) a claim from a Readings theorem that carried the target's name, (6) a claim from a challenge helper proved from another challenge's `sorry`. (4)–(6) pass the replay's axiom gate and the text cross-check too. Control `coverage/` (14 claims): the 2228Z checker "closes" 9, four of them wrongly (R3, R10, R12, R14) and R1 only through an unsound step; this run's checker closes 9, none wrongly, including every claim the old one closed rightly.

**Weakest unchecked step:** the sweep's counts are not yet read. Rows whose counts drop (claims closed by the text count or by the six unsound rules) are corrected only when a run reads `coverage_sweep.py` over runs 48453812054 and 48453830507.

## Environment
Repo reachable; `add_repo` not exposed, clone present. `start_run.sh`: Lean 4.35.0, Mathlib cache. OpenAI's release at 3344da5 cloned blob-filtered (`/home/claude/oai-math`). 2 cores, 7 GB. CI: external.yml runs listed below.

## 1. O157 and O159 statement-level readouts (the previous run's Next)
- **O157 (Heisenberg):** O-heisenberg-c 48431766558: Lean count 4/8 (text count 8/8). Two causes. (a) The checker missed `ClosureH.B_translation_proved : ∀ d ℓ x A, B_transl_Stmt d ℓ x A` (an alias under `∀` binders; only the head of the whole type was unfolded). Fixed; O-heisenberg-ab 48441317439 then closes reader B's translation claim (3/8 on that line, 2/8 before). (b) **Real:** the three `reading_dynamics` claims (Nachtergaele–Ogata–Sims Theorem 2.2: limit along every exhausting sequence, every d and S, continuity in t; reader C: a dynamics on every model) are proved only in the form the frozen statement asserts (boxes, d ≥ 3, 2S ≥ 1). Row corrected: coverage not 8/8; verdict for thm:main unchanged (each reader marks the claim as cited background, "not part of thm:main"); the general existence of the dynamics is NOT DONE.
- **O159 (diluted spin glass):** O-diluted-abc 48431787979 died silently in the coverage step; 48441317439 printed "check exit 1" with no log. Reproduced locally on that run's build artifact: `Closure.DWellA` and `Closure.DFunB` both declare `ClosureD.Vs_pos`, so no file can import all closure modules. `replay.sh` now falls back to one environment per closure module plus one with the readings alone, merged by `scripts/external/coverage_merge.py`. Result (local, hardened checker): **4/4**, row updated.

## 2. The coverage checker attacked (`coverage/`, `scripts/external/coverage_check.lean`)
Control in core Lean (seconds), 14 claims, run on the 2228Z checker, on this run's intermediate checker and on the final one (README there). Changes, each with its control case:
- program aliases unfolded along the `∀` spine (R1, R6, R7); conjunction tree matched at every node, whole type first (R8, R9: the intermediate checker lost R8, seen on O123's `ReaderC.reading_thm1_1_hyperbolic` after 135 jobs were dispatched; cancelled and re-dispatched);
- `F ↔ claim` closes only if F is frozen, else CONDITIONAL on F (R10, R11);
- claim universes rigid; a closure proved at particular universes is reported UNIVERSE-SPECIALIZED, not closed (R12, R13);
- a theorem of the challenge module that is not a verified target is frozen only if proved there without `sorry` (R14).
- `replay.sh`: the coverage block never exits silently (a failing `grep` under `set -e -o pipefail` killed the step), and prints files, disk, memory and logs when the check fails.

## 2b. Red team (`redteam/README.md`)
A fresh Opus subagent given only the checker and its control reproduced holes (4)–(6) above plus closures resting on `sorry`/axioms/opaque values in their proofs (caught by the axiom gate, now also by the count) and readings claims the count never saw (`private` theorems, Prop-valued axioms and defs). All fixed and rerun on its cases; R16 (universes) and R17 (sorry'd helper used in a proof) added to the control. The sweep dispatched before this (48448200921, 48448222218) was cancelled; its 19 finished lines are not used.

## 3. Coverage re-check of every DONE line, cheaply
- `external.yml` input `coverage_only` (`COVERAGE_ONLY=1 scripts/external/dispatch.sh …`): build, compare, axioms, statement-level coverage; job `coverage (NAME)`, never read as a replay verdict (`replay_status.py` reads only `replay (NAME)`); no nanoda, no leanchecker shards (about 400 shard jobs saved); fails unless COMPLETE. Tested: O-variance 3/3 success, O-coboundary 3/6 failure (48442228093).
- `scripts/external/coverage_sweep.py <runs> --out <dir>`: per line and per DONE family; PARTIAL when a row's line was not read; flags open claims whose row names neither the claim nor its bridge.
- Sweep dispatched with the final checker (58816949): **48453812054** (68 lines) and **48453830507** (67 lines), every manifest line with blind readings named in a DONE row of `EXTERNAL_O.md`. Two earlier dispatches (acb33c2d's checker, then 01a17b63's) were cancelled when the control and the red team found the holes above.
- ELSEWHERE: a closure resting only on the target of another challenge module (O4: O-plane7's bounds readings assume O-plane5's `no_proper_five_coloring`) is reported ELSEWHERE, and `coverage_sweep.py` closes it for the family when that target is a line the row names.
- Full re-replays of this run with the intermediate checker (48441339350: O-threestate-sup/-tc, O-hypercone, O-treewidthl1, O-harmonicdim, O-coulomb, O-chobstruction; 48442032447 O-heisenberg-c; 48441317439): replay verdicts valid; their coverage counts are superseded by the sweep.

## 4. First sweep results (`sweep_partial/`, read at the end of the run)
15 DONE families read so far with the final checker: 12 COMPLETE at statement level (O4 through ELSEWHERE: 9/9, O6, O11, O13, O16, O23, O25, O28, O29, O30, O35, O87), O72 3/6 and O75 5/14 INCOMPLETE, O85 PARTIAL. Every open claim is one the row already records (O72: the noise-sensitivity corollary, "undisclosed coverage gap"; O75: paper 1's corollary and paper 2, "no frozen statement"; O85: reader B's two helper facts). No new row discrepancy so far; O157 (corrected above) is the only one this run found.

## Next
- Read the rest of the sweep: `python3 scripts/external/coverage_sweep.py 48453812054 48453830507 --out runs/<run>/sweep`. For every INCOMPLETE family, read the row: an open claim the row presents as closed is a row correction (as O124, O157), and a DONE whose headline claim is open is a finding. UNIVERSE-SPECIALIZED notes: decide per claim whether the reading's universe generality is part of the source's claim (usually not: record, do not downgrade, unless the row says "for every universe").
- O157: expected 5/8 at statement level on the sweep (B translation now closed).
- Previous Next items still open: the four stuck lines (O-planarpacking, O-mub, O-sunflower, O-erdosap), nanoda bump of the main judge.
