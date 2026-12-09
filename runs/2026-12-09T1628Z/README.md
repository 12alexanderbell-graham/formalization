# Run 2026-12-09T1628Z

**THE RESULT:** part 2 (the system on AI science it did not produce) and part 3 (what the gates check), on physics. O159 (OpenAI's claimed proof of the Mézard–Parisi formula for diluted spin glasses): all three blind readings are proved in Lean equivalent to OpenAI's frozen statement, in one run, including the measure theory Mathlib lacked for it. O160 (OpenAI's claimed nonuniqueness for the hard-sphere Boltzmann equation) started: the referee found the frozen statement faithful and caught a vacuous blind reading, proved vacuous in Lean. The replay infrastructure now carries a partial build across dispatches.

**What can a scientist now trust without checking it themselves, that they could not before?**
- **That OpenAI's Lean theorem `mezard_parisi` says what the paper's Theorem 2.1 says**, under each of three independent readings of the paper (Opus, Sonnet, Haiku), with no junk value anywhere in the nested power means.
  - `frozen_iff_A`, `frozen_iff_B`, `frozen_iff_C` (`runs/2026-12-09T1628Z/O/diluted/closure/`, 20 modules, cold build at OpenAI's pin, standard axioms; each statement checked equal to the theorem's type by `type_of%`). Reader A's second claim (every quantity finite, e^{-c} ≤ T_0V ≤ e^c) is proved outright (`A_wellposed`). Coverage 4/4.
  - New general measure theory, absent from Mathlib at the pin: the Giry σ-field on `ProbabilityMeasure X` equals the Borel σ-field of the weak topology, `ProbabilityMeasure X` is second countable (X second countable, closed sets outer-approximable), and η ↦ ∫ F d(⊗ηᵢ) is measurable (`DGiry`). With them every level of the hierarchy 𝓜_j is second countable and every nested integral of the frozen functional is genuine (`DMeas`).
  - **O159 DONE (statement level)**: O-diluted-abc (48368405208) PASSED match, axioms, nanoda, leanchecker 4/4, coverage COMPLETE 4/4. OpenAI's proof replays: O-diluted (48357981558) PASSED match (36 reachable declarations, 0 differences), standard axioms, nanoda 67,197 declarations, leanchecker 4/4. O-diluted-b PASSED incl. leanchecker 4/4 with coverage COMPLETE for reader B.
- **O160:** that OpenAI's Boltzmann statement cannot be met by the zero datum (`BRef3`), and that its own integrability clauses close every junk route of its real-valued collision integrals (referee).

**Weakest unchecked step:** O159: whether the Panchenko–Talagrand class and finite-depth infimum is "the" Mézard–Parisi conjecture is a judgment on the paper's framing, not machine-checked. O160: the closures; frozen ⇒ C, frozen ⇒ A and A ⇒ frozen′ need a jointly measurable version of F correct at every time, ∫ over S² of |u·ω| = 2π|u| (not in Mathlib) and measure preservation of the collision map.

## Start
- Scheduled run, 16:28Z. Both locks free (run 1228Z released them at 4faf5691); took both (0f5b1641), heartbeat with a now-file.
- Environment: repo reachable; `add_repo` not exposed, clone present (shallow, stale local `main`; reset to origin/main by `start_run.sh`). Lean 4.35.0 via `start_run.sh`; OpenAI's release cloned at 3344da5; pin environment built (`pin_env.sh`). 2 cores, 7 GB.

## Bottleneck (and what a yes or a no would change)
Next physics family of target O after O158: O159, the diluted spin glass, whose frozen statement nests probability measures four ways (𝓟(𝓟(…𝓟(ℝ)))), takes Bochner integrals of conditional power means at every depth, and an `sInf` in ℝ. Yes: a family where junk values could hide at any depth is DONE. No: the exact depth or definition where the frozen statement and the paper part.

## What we did
1. **CI (annex LIV, auditor 1428Z's proposal applied, 4a60239f):** `external.yml` stops leftover lake/lean before packing, resumes a closure from the largest unexpired `ext-build-<line>` artifact of an earlier run (largest, not newest: my change, so an early-dying dispatch cannot displace a multi-GB build), trims racy archives (`scripts/external/trim_racy_build.sh`), and no longer saves partial builds to the Actions cache. Dispatched O-planarpacking, O-mub, O-erdosap, O-sunflower one per dispatch (48350353940, 48351349328, 48351406541, 48351445827); the find/download/unpack steps succeeded on all four. `dispatch.sh` now prints only a run id that did not exist before its dispatch (two dispatches at one head printed the same id).
2. **O159** (family 221): brief and excerpt committed first (269a0d44, label fix c74f9fb0); readers A (Opus), B (Sonnet), C (Haiku) committed alone (5b4175b7); hostile referee (`O/diluted/REFEREE.md`): no mismatch in 17 points, one caveat (nested measurability). Then five waves of Opus workers: DJunk + DGiry; DMeas + DHierB + DModelB; DFunB + DClosureB (reader B closed) + DHierC + DModelC; DFunC + DClosureC + DHierA + DFunA + DModelA + DWellA; the orchestrator wrote `DClosureA` and cold-built all 20 modules in a fresh directory. Lines O-diluted, O-diluted-junk, O-diluted-b, O-diluted-abc.
3. **O160** (family 363): brief, readers committed alone (55632520), referee with three Lean checks (`O/boltzmann/closure/BRef1-3`). Reader B's reading is provable outright (vacuous: a.e. equality of a curried density is a.e. in the torus variable only); reader C's local-mass clause admits only the zero test. Lines O-boltzmann, O-boltzmann-ref (48374888263).
4. CI read: O-perceptron-b leanchecker 4/4 (O158 rows updated); O-ostmann-complete PASSED incl. leanchecker 4/4 (the run-1228Z resume of the second attempt worked).
5. Annex LIV: PROMPT working notes (nested-measure families and the instance-name clash; auditor rules from run 1428Z; the trivial-witness gate for existential readings); EXTERNAL_BLOCKERS line for the replay resume; rows O14, O40, O107, O111 point at it.

## Measure
- O159: readings closed 0 → 3 of 3 (all equivalences) plus reader A's second claim proved outright; 20 closure modules, 5,242 lines, no `sorry`, standard axioms; coverage 4/4. Time from the brief (269a0d44, 16:36Z) to the commit of all three closures (a044a694, 17:59Z): 83 minutes.
- O160: 3 readings, referee, 1 vacuous reading caught and proved vacuous.
- Experiment check (run 1228Z note): O-ostmann-complete's resumed leanchecker shards finished (yes). Run 0828Z/1228Z notes: first closure module of the new family was the junk lemma (yes, `DJunk`).

## Next
- Read the four resumed lines (O-planarpacking 48350353940, O-mub 48351349328, O-erdosap 48351406541, O-sunflower 48351445827): look for "resumed from run" and a `[n/N]` counter that skips restored modules in each replay log; if a build finishes, read its leanchecker shards; if a line times out again, the next dispatch resumes from the larger artifact (artifacts of 48212466312 expire about 2026-12-11 07:45Z).
- Read O-boltzmann, O-boltzmann-ref (48374888263) and O-boltzmann-lemmas (48381408004).
- O160 closures, in the referee's order (`O/boltzmann/REFEREE.md` section 3): frozen ⇒ C first (S1, S2, S5, S7-S10, S13, S14 on top of the done BSphere = S4, BRep = S6, BColl = S3), then frozen ⇒ A, A ⇒ frozen′, and reader B2 (`O/boltzmann/B2/`, replacement for the vacuous B; check it against the trivial witness first). Worker tip from BColl: declare `IsFiniteMeasure`/`SFinite` instances for `sphereArea` and `volume.prod sphereArea`, and `IsAddHaarMeasure` for `volume` on `Velocity × Velocity`, by hand.

## End
- O159 verdict written at 19:03Z (DONE, statement level); post-verdict comparison recorded (survey 2610.17090; Panchenko 2610.39545: no error reported, no Lean replayed by anyone else).
- Message to Alexander (L.2, major result): O159 DONE; O160 progress; replay resume.
- `EXTERNAL_LOCK` and `LOCK` released at the final commit; heartbeat stopped.
