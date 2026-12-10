Finished (locks released at the end; leanchecker shards and the rest of the coverage sweep continue on CI).

# Run 2026-12-10T0228Z

Role: scheduled; lock holder from 02:29Z (`LOCK` and `EXTERNAL_LOCK`, both free since 93ee3d1c).

**THE RESULT:** part 3 (the gates on AI science the program did not make). Reading the statement-level coverage sweep, the open claims of DONE rows that the rows called "no Lean statement" were attacked instead of recorded: a read-only survey of OpenAI's library found proofs for most of them, and this run closed 31 blind readings in eight families, each compiled at OpenAI's pin and counted by the Lean coverage gate; the gate itself could not count closures that use the library (they clash with the challenge), and now can.

**What can a scientist now trust without checking it themselves, that they could not before?** That several results OpenAI's release presents as formalized, but which no comparator challenge states, are proved in the release with the meaning three independent readers gave them: O99's headline Theorem 1.1 (the explicit counterexample sequence; until now only its consequence was checked), O101's answer to Naor's question and the James–Enflo characterization (outside the solution's import closure; scope 327 claims them), O81's forward implication without the approximation property, O98's three remarks before Theorem 1.1. Plus, from the frozen statements or from Mathlib alone: O80's Corollary 1.2, O90's Finite truncations lemma (continuity and independence of representatives), O85's two helper facts, O2's last reading. Measure: statement-level coverage of these eight families 37/81 → 68/81 reading claims (sweep counts → this run's counts).

**Weakest unchecked step:** the sweep is still running (about 50 of 135 lines left at the end of the run), so rows of families not yet read have not been compared with their Lean count; and leanchecker had passed on three of the eight re-replays below (O-matrixremoval, O-kahnkalai, O-markov 4/4; O-catalan, O-cotype 3/4 with one shard running), the rest still queued or running.

## Environment
Repo reachable; `add_repo` not exposed, clone present. `start_run.sh`: Lean 4.35.0, Mathlib cache. OpenAI's release at 3344da5 (`/home/claude/oai-math`), pin environment (`scripts/external/pin_env.sh`, Lean 4.34.1), replay builds fetched with `fetch_build.sh` (O-markov, O-matrixremoval, O-cotype, O-kahnkalai, O-trihilbert). 2 cores. CI: runs below.

## 1. The sweep, read so far (48453812054, 48453830507, plus 48442228093 for O-variance)
54 DONE families read at the end of the run (`sweep/families.md`): 29 COMPLETE, 23 INCOMPLETE, 2 PARTIAL. Every open claim was compared with its row (by hand for O2, O72, O75, O80, O81, O85, O90, O98, O99, O101, O124, O134, O142, O144, O152; by a read-only subagent for O106, O118, O122, O123, O125, O126, O129, O145, O149): **no DONE row presents an open headline claim as closed.** One count corrected: O122 coverage 9/13, not 10/13 (reader B's existence of the free Ising law is closed only below the threshold; the row's own text said four open). Discrepancies of a different kind: the open claims of O2, O80, O81, O85, O90, O98, O99, O101 were provable, and are now closed (section 2).

## 2. Open claims closed (each compiled locally, at the pin where it imports the library; counts by `#closure_coverage`)
| Family | Claims closed | From | Module | Count |
|---|---|---|---|---|
| O2 | reader C `reading_alt` | frozen | `O/catalan/ClosureAlt.lean` | 7/8 → 8/8 (CI 48459049147) |
| O80 | Corollary 1.2 (limsup), A B C | frozen main (A, C), outright (B) | `O/classicalon/ClosureCor.lean` | 3/6 → 6/6 (CI 48464588442) |
| O81 | forward implication without AP, A B C | library: `nontrivialType_of_kConvex`, `kConvex_dual_iff`, `finiteCotype_pair_of_nontrivialType` | `O/cotype/ClosureForward.lean` | 3/6 → 6/6 (CI 48462858335) |
| O85 | reader B's two helper facts | outright | `O/threshold/ClosureHelpers.lean` | 6/8 → 8/8 (local; CI 48465811629 queued) |
| O90 | Finite truncations lemma: a.e. absolute convergence + continuity (library `continuousAt_cyclicHard` and coordinates), independence of representatives (outright: Tonelli on translated null sets), A B C | library / Mathlib | `O/trihilbert/ClosureTrunc.lean`, `ClosureRep.lean` | 5/23 → 11/23 (pin, local; CI 48466277398 queued) |
| O98 | p_E ≤ p_c (A B C), attainment and positivity (B) | library `Thresholds.lean` | `O/kahnkalai/ClosureRemarks.lean` | 6/11 → 11/11 (CI 48463228212, leanchecker 4/4) |
| O99 | **Theorem 1.1** (explicit sequence), A B C | library `counterexample_sequence` (solution module) | `O/matrixremoval/ClosureSeq.lean` | 3/6 → 6/6 (CI 48462520925, leanchecker 4/4) |
| O101 | reader B Thm 1.1 + characterization at every universe; Naor's question (A, C; B literal), James–Enflo (A, C; B at every universe through `ULift`) | frozen; library `ClassicalRenorming.lean` | `O/markov/ClosureU.lean`, `ClosureRenorm.lean` | 4/13 → 12/13 (CI 48463908488, leanchecker 4/4) |

Still open there: O101 reader B's Naor reading asks for one norm both uniformly convex and smooth (Asplund averaging; not in the library); O90's `2 log(R/ε)` bound (provable with Mathlib: Jensen in `t` for the finite measure dt/|t| on the annulus, Tonelli, Cauchy–Schwarz on `|F|^{3/2}`, `|G|^{3/2}` and translation invariance; not done), joint principal value and the scalar Λ claims (not in the library). Survey of the library (read-only fork): O72's noise-sensitivity corollary and O75's paper-2 claims are not proved anywhere in the release.

## 3. Gates repaired (annex LIV)
- `replay.sh`: a closure module that imports the outside library clashed with the challenge in the coverage step ("environment already contains"), so such lines had no statement-level count; it is now checked in its own environment without the challenge (the target names resolve to the solution's theorems, which the compare step matched to the challenge). Seen working on O-matrixremoval, O-cotype, O-kahnkalai, O-markov.
- `replay.sh`: outside modules a program file imports are copied and built (O-markov 48460923887 failed: `ClassicalRenorming` is outside the solution's import closure).
- `compile_closure.sh COVERAGE=…` and `pin_compile.sh COVERAGE=…` print the statement-level count locally (control: compile_closure reproduced CI's 7/8 on O-catalan before the new closure, 8/8 after).
- `coverage_sweep.py`: one missing job log no longer stops the sweep (line UNKNOWN).
- Not fixed: the text cross-check (`coverage.py`) counts a reader's `def X : Prop` (O99 reader C's `PolyRemovalConjecture`, O78's `DualityConjecture`) as a claim, so those lines print INCOMPLETE with the Lean count complete.

## Next
- Read the rest of the sweep: `python3 scripts/external/coverage_sweep.py 48453812054 48453830507 48442228093 --out runs/<run>/sweep` and compare each remaining INCOMPLETE family with its row (O105 UNKNOWN: O-indepsets log 404, re-read; O152, O155 and later lines).
- Read the leanchecker shards of 48459049147 (O-catalan), 48462858335 (O-cotype), 48464588442 (O-classicalon), and the replays 48465811629 (O-threshold), 48466277398 (O-trihilbert); update rows O2, O80, O81, O85, O90 (each has a pending note below its DONE).
- Before recording another "no Lean statement": survey the library (PROMPT working note of this run). Candidates still open in DONE rows after the sweep is read.

CI of the main judge (`lean.yml`) not run: every commit of this run carries the skip marker (nothing under `Checked/` or `Work/` changed); `scripts/goal_guard.py` run locally: ok.
