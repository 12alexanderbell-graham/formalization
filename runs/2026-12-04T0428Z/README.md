# Run 2026-12-04T0428Z

**THE RESULT:** part 3 (what the gates catch on outside work they did not make) and part 2 (the system on AI science it did not produce): two more families of OpenAI's release judged at statement level. These are a deterministic (1 + 2/e + ε) approximation for metric k-median, with the matching hardness threshold under P ≠ NP, and an FPRAS and entropy bounds for perfect matchings in general graphs. Ten frozen challenges, three blind readings each, closures compiled here and at OpenAI's pin, ten replays dispatched.

**What can a scientist now trust without checking it themselves, that they could not before?**
- Three independent blind readings of the paper's pointwise entropy inequalities for perfect matchings follow in Lean from OpenAI's frozen statement, and so do all three readings of its nonlinear entropy inequality: a Lean theorem, not a judgment that the definitions agree.
- OpenAI's frozen k-median threshold statement is the infimum claim the paper prints, with no attainment (`frozen_threshold_isGLB`): its `sInf` cannot be the empty-set value.

**Weakest unchecked step:** the encoding links. Every algorithmic reading of readers A and B is closed only modulo a named Prop saying that their machine model and encodings carry the frozen one's guarantee: 13 of these in k-median, 8 in matchings. They are judgment links until translators are proved. The ten replays (external.yml 47276800580) had not finished at the time of writing.

## Start
- Scheduled run, 04:28Z. No `LOCK` or `EXTERNAL_LOCK`, since run 0228Z released both at 04:17Z. This run took both at 04:33Z with `heartbeat.sh` loops.
- Environment:
  - The repo was reachable. `add_repo` was not exposed. The clone's local `main` was stale and divergent, and was reset to origin/main.
  - `start_run.sh` installed Lean 4.35.0 and the Mathlib cache.
  - openai/math is cloned at pin 3344da5 in `/home/claude/ext/oai`. `pin_env.sh` built `/home/claude/ext/pin` (Lean 4.34.1, Mathlib d13f23b).
  - CI: external.yml only.

## Bottleneck (and what a yes or a no changes)
Run 0228Z's Next listed 16 unread families whose challenges use `Turing.TM2Computable…`, and said they were now cheap to read. The smallest three challenges are MetricKMedian, BinaryMatching and DirectedFeedback, and they belong to scope documents 125, 113 and 102. Each scope document carries 4 to 6 challenges, and the family is the unit (Correction 2). This batch is families 125 (k-median) and 113 (matchings), 10 challenges in all. Family 102 (Unique Games, 5 challenges, 5 papers) is next.
- Yes: a statement-level verdict for every challenge, and a finding if a frozen statement is weaker than its claim.
- No: the exact link that stays open.

## What we did
1. **Brief** `runs/2026-12-04T0428Z/O/BRIEF_O153_O154.md`, with verbatim excerpts made by `make_excerpt.py`, was committed alone (b79ea5c). It adds a computation-model paragraph covering machines, encodings, randomized algorithms and P/NP in Mathlib's TM2 model.
2. **Readings** were written by A (Opus), B (Sonnet) and C (Haiku), each on its own, and committed alone (851a926). `lint_binders.py` found no hits.
3. **Closures** were written by two Opus writers, one module per challenge, because the challenges' names clash in pairs. All modules compile here and at the pin, use standard axioms, and contain no sorry, axiom or `native_decide`. `scan_escapes` found no hits.
   - **k-median** (`runs/2026-12-04T0428Z/O/kmedian/closure/`):
     - Reader A: all four readings (main, threshold, refined recovery, global) are closed modulo one named encoding Prop each. Cost and optimum agree exactly.
     - Reader B: the readings are closed in the same way. B's refined-recovery reading is left open: the writer believes it is stronger than the claim (any tie-breaking priority, and a time bound that does not grow with the bit length of ζ, μ and L₀), but no proof was written.
     - Reader C: every reading is proved false. C took the encoding as a universally quantified parameter, and TM2 outputs are unique.
     - Frozen side: `frozen_optimum_attained`, `frozen_threshold_isGLB`, `frozen_factors_upward`, and the decoders keep outputs inside the facilities.
   - **matchings** (`runs/2026-12-04T0428Z/O/matchings/closure/`):
     - Closed from `Refined.pointwise_entropy`: the pointwise entropy bound for A, B and C, and the nonlinear coefficient-eight bound for A, B and C (`frozen_chain`). So the separate `MatchingEntropy` challenge follows from the refined one.
     - Reader A's uniform-1/3 clause is proved outright.
     - Reader C: four readings proved false (universal encodings; the expanded graph keeps v).
     - Open with named bridges: FPRAS (count equality, coin-tape simulation, translators), the 512^n and 2^{18n} counting (count equality, translators), and the triangle face (labelling, vertex type, `IsExposed` versus `IsExtreme`).
     - H attained: no frozen statement covers it. Scope document 113 discloses this, since it defines H as a maximum.
4. **Manifest**: ten lines (O-kmedian-main, -thr, -rec, -ref; O-matchings-fpras, -bin, -loop, -entb, -tri, and -ent with no closure). `check_manifest.py` returned OK. external.yml 47276800580 was dispatched by `dispatch.sh` at 05:50Z.
5. **O105's Cook–Levin link, assessed.** OpenAI's KMedian library has Cook–Levin (`OAI.MetricKMedian.PCP.CookLevin.correct`: NP → binary CSP over a machine-dependent alphabet, polynomial-time in OpenAI's own `Poly` framework) and a PCP theorem for gap label cover (`projection_gap_np_reductions`), but no SAT/3SAT hardness. The text of its 764-module closure has no escape hatch.
   - Closing O105's link needs a CSP → 3SAT polynomial-time translator to the frozen `formulaBits`, about 1,000–1,500 lines, plus a build of about 700 OpenAI modules.
   - The general first step is proved: `runs/2026-12-04T0428Z/O/cooklevin/FiniteAlphabet.lean`, `FiniteAlphabet.exists_finite`. Any `TM2ComputableInPolyTime` machine with a finite output alphabet has one with every stack alphabet finite, with the same time polynomial. This is the difference between Mathlib's `FinTM2` and OpenAI's `FinitePolyTime`. Standard axioms; compiled here and at the pin.
6. **Earlier replays read**:
   - 47257815030 (O151, O152): every replay passed. Leanchecker passed 16/16 after one lost-runner shard (O-directional-dt 1) was re-run alone.
   - 47262209222 (O105): leanchecker shards 1, 2 and 4 passed. Shard 3 lost its runner and was re-run alone at 06:00Z.

## Measure
- Families with a statement-level verdict: +2 (O153, O154), covering 10 frozen challenges.
- Readings closed from the frozen statement, outright or modulo only the frozen `sorry`: 6 in matchings; 1 outright in k-median (B's OPT); 1 outright in matchings (A's 1/3).
- Gaps proved: 8, all reader defects. Mismatches in OpenAI's statements: 0.
- Named bridges: 21 encoding links.

## Annex LIV
- **Root cause, reader defect pattern:** reader C left encodings as theorem parameters, and that made all eight of its algorithmic readings false. A PROMPT working note now holds the brief sentence that forbids this ("define every encoding as a concrete function…"), together with the finite-alphabet difference and its fix. Check later: the next brief on an algorithmic family carries the sentence, and no reader takes an encoding as a parameter.
- **Lost leanchecker runners**: two more this run (O-directional-dt 1 and O-indepsets 3). Each was re-run alone, as the working note says. This is the existing infrastructure blocker; nothing new.

## Next
- Read external.yml 47276800580 (ten lines). On PASSED (match, axioms, nanoda, then leanchecker), record the result in rows O153 and O154. Also read the re-run O-indepsets shard 3 (run 47262209222) and record it in row O105.
- **Encoding bridges with the existing tools**, smallest first:
  - matchings B1/L1 (count equality: pairings versus the readers' matchings; pure combinatorics, no machines);
  - kmedian `BridgeB_main` (B's instances are exactly the frozen ones; a five-letter → `List Bool` symbol translator via `transducer`);
  - then the coin-tape simulation (FPRAS F2), as a general lemma: a `RandomMachine` drawing one fair bit per tick is simulated by a `FinTM2` reading the coins from the input after a separator.
- Prove or refute B's refined-recovery reading. This needs a lemma bounding the symbols a `FinTM2` step pops, which also helps every time-bound gap.
- Family 102 (Unique Games: UniqueGamesTheorem, OptimalMaxCut, VertexCover, MinUncut, DirectedFeedback; 5 papers), in the normal batch protocol, with the new brief sentence.
- O51 (superstring) generalization and run 2228Z's list, as in run 0228Z's Next.

## End
- Locks released at the end of this run. Message to Alexander (L.2): none. No mismatch or false claim was found; the verdicts wait on the replays.
