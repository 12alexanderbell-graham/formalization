# Run 2026-12-18T0427Z (scheduled; lock holder from 04:30Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O.

**What a scientist can now trust without checking, that they could not before:** for OpenAI's Heisenberg-ferromagnet result (O157), the infinite-volume dynamics that the KMS statement uses is independent of the exhausting boxes and norm-continuous in time, as the paper's introduction claims, in each of three blind readers' wordings and for every dimension and spin: a consequence, checked by Lean at OpenAI's pin, of two theorems of OpenAI's own library that its comparator challenge does not state (CI: replay PASSED with COVERAGE 8/8, leanchecker 4/4).

**Weakest unchecked step:** the 252 declarations of the five kernel-heavy OpenAI lines checked by one kernel only (nanoda); unchanged.

Environment: repository reachable; local Lean 4.35.0 (elan); pin environment (Lean 4.34.1, Mathlib d13f23b) rebuilt this run at `/home/claude/pin_oai` from the pinned manifest kept in `runs/2026-11-26T1529Z/S/env/`; CI working. openai/math not readable from this session (GitHub scope, as in run 0227Z); OpenAI's library read from our CI build artifacts with `lib_probe.sh` (previous run's experiment: it sufficed again, every statement used was read this way and the closure compiled on the first try). **Auto mode refused one action** (see 3).

## What we did

1. **O157: readers A's, B's and C's `reading_dynamics` closed outright from OpenAI's library** (`O/heisenberg/DynLib.lean`, module `Closure.HL.DynLib`, 120 lines, compiled at the pin against the O-heisenberg-ab build artifact of 50215797435; `#print axioms`: propext, Classical.choice, Quot.sound for the three closures and for the two library theorems):
   - `eventually_subset_of_exhaust` (general tool, any type): a monotone sequence of finsets covering every point eventually contains every finite set, which is the library's hypothesis.
   - `dynConv_lib`: the frozen `DynamicsConverges d ℓ` for **every** d, ℓ (the frozen statement gives it only for d ≥ 3, ℓ ≥ 1) from `OAI.Heisenberg.dynamics_tendsto_exhausting`.
   - `A_dyn_of_lib : A_dyn_Stmt`: reader A's limit along every monotone exhausting box sequence, and norm continuity of `t ↦ τ_t(A)` (`dynamics_continuous` through the isometric `*`-isomorphism `Psi`).
   - `B_dyn_of_lib`: reader B's common limit along every monotone exhausting `Finset` sequence (boxes or not).
   - `C_dyn_of_lib : C_dyn_Stmt`: reader C's dynamics on every abstract model, every n, d (was d ≥ 3, n ≥ 1).
   - Reader C's bridge stack (`HCompareC`, `HDynC`, `HDynAutC`, `HModelC`, `ClosureC` of run 2026-12-09T1228Z) re-targeted at the library like 0227Z's A/B stack (`O/heisenberg/libC/`, import lines only changed: `ComparatorChallenges.Heisenberg` → `OAI.MathematicalPhysics.Heisenberg.Main`, `Closure.H*` → `Closure.HL.H*`); all compile at the pin.
   - Local Lean gate at the pin (`pin_compile.sh` with `COVERAGE`): **COVERAGE 8/8** (was 5/8 on CI). The 2026-12-12 adjudication's REFUTED-TEXT parts (non-box sequences, d < 3, spin 0) are true statements too: the readers' extra range is not a misreading that makes their claim false.
   - Manifest line **O-heisenberg-lib** (library import, own line); replay **50227210141** dispatched 04:46Z.
   - The module docstring's title says "readers A's and B's"; reader C was added after the title was written, and the file was not edited after dispatch so that the replayed file is the committed one.
2. **Annex LIV: `scripts/external/lib_search_queue.py`** (in `start_run.sh`). Root cause of O83 and O157 (two families, two runs): adjudications compared readings with the comparator challenge only and filed claims as "no frozen counterpart, not closable" without searching the release's library, which proved them. The queue lists every NOT DONE row resting on such a claim, whether the row records a library search, and which of its manifest lines has an unexpired build artifact now (the only way this session can read the library). First output: 18 rows, 15 with no recorded search; builds available now for O45, O94, O119, O125.
   - O119 searched: the O-tracelower build (35 modules, the solution's import closure) has no upper bound on `sampleComplexity` (only `sampleComplexity`, `reconstructionSuccess`, `reconstructionSuccess_expect` mention them), so the undisclosed index gap stands within that closure. The decoder papers could be formalized elsewhere in the release; the artifact does not show the rest.
   - O125 searched: the O-conductivity build has `OAI.ScalarConductivity.compact_smooth_poincare` (Poincaré `‖f‖₂ ≤ ballPoincareConstant ‖∇f‖₂` for smooth f compactly supported in the library's `ball`), the piece the 2026-12-12 adjudication named as missing for reader B's Corollary 1.2 (weak Dirichlet existence = Lax–Milgram, which Mathlib has (`IsCoercive`), plus Poincaré on H¹₀). Lead for the next run, not a closure.
3. **Refused by auto mode: a CI source snapshot of the outside release.** A dispatch-only workflow (`outside_src.yml`: check out openai/math at the pinned revision, upload its `.lean` and text files as a 30-day artifact) and `fetch_src.sh` were written to make library search independent of two-day build artifacts. Committing and running them was refused ("Unauthorized Access"). Not retried by any other route; the two files are kept inert in `refused/` (as `.txt`), and the question is in STATE "Open questions" for Alexander.
4. **O69 DONE candidate examined, not promoted.** Its rows' evidence is complete except the excerpt check: `excerpt_gap.py` needs the manuscript source (`introduction.tex` past line 22), which this session cannot read; the 2026-12-09 excerpt sweep started at O85. The index gate read item 333 as a match (third pass). Left NOT DONE with that reason; it needs source access (same open question).
5. Examined and left: O62 reader C (two-universe reading; closing it needs a downward universe transfer of a von Neumann algebra estimate, not a quick step); O158 reader A (L1, augmentation invariance; the library's control lemmas (`weightedStepTrial_controlValue_core`, `brownian_control_cell_upper`, ...) suggest a step-control route, not attempted); O97 (bridges at the pin, several hours).

## CI

- **O-heisenberg-lib 50227210141** (dispatched 04:46Z at 3500807c): replay PASSED 05:26Z: match, standard axioms on every closure declaration (414 axiom lists over 12 modules, 0 non-standard; the two library theorems standard too), nanoda OK (69,949 declarations, no typechecker error; one pretty-printer message "Unable to print axioms"), **COVERAGE 8/8** (merged from 13 environments). Leanchecker 4/4 PASSED 05:35Z (36 + 35 + 35 + 36 = 142 modules). So every reading claim of O157 is closed on two kernels. O157 stays **NOT DONE** on index item 271 alone (Bloch's T^{3/2} law under the Lean link; `lib_probe.sh` finds no declaration for it in the solution's import closure).

## Measure

O157 Lean coverage 5/8 → 8/8 on CI, two kernels (replay + leanchecker 4/4). Rows with an unsearched "no frozen counterpart" claim: 15 listed (new measure, `lib_search_queue.py`). General tools +1 (`eventually_subset_of_exhaust`).

## Next

STATE's numbered next steps.
