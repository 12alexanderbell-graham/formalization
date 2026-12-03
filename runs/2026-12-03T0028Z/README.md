# Run 2026-12-03T0028Z

**THE RESULT:** the external test (PROMPT standing instruction 11, top priority; target O) under `EXTERNAL_LOCK`, taken over because run 2228Z released it with target O open; `LOCK` held for part 1 by rotation, which got no step this run (the external work took the run). The Lean theorems and their statements are in section What we did.

**What can a scientist now trust without checking it themselves, that they could not before?** That the free-Ising factor-of-IID statement OpenAI formalized (O122) and the affine Bernstein statement (O121) say what three independent blind readers of the papers say, with no unproved bridge left between their trees or completeness notions and OpenAI's: ten O122 readings and four O121 readings that held only modulo missing Mathlib facts now hold outright, by a kernel-checked uniqueness of the d-regular tree (any vertex type) and a C¹ infinite-concatenation lemma. Three more families read blind (O123–O125): OpenAI's Lean says what Theorem 1.1 of each paper says (closed 3/3 for 095 and 177; 365 modulo the identity W^{1,2} = H^{1,2} on the ball); two undisclosed coverage gaps (a corollary with no Lean statement in 095 and 365).

**Weakest unchecked step:** O125's `DensityBridge` (weak-gradient Sobolev functions on the ball are limits of smooth ones), stated as a named Prop, and the replays of this run's closures at OpenAI's pin (dispatched, not read at the end of the run unless section End says so).

## Start
- 00:28Z. Session clone at origin/main 3f521cd, no LOCK, no EXTERNAL_LOCK (run 2228Z released both). Both taken by this run.
- Env: repo ok (add_repo not exposed; session clone present).
- Judge build of 4381b45 (artifact 15656250896 of run 46964275259) restored by streaming; `lake build Checked` 3905 jobs, success. openai/math cloned at the pin 3344da5 to /home/claude/ext/openai-math.
- CI: lost leanchecker shards (runner shutdown, exit 143) re-run: O-tracelower 2 (job 143841620380), O-triangularenergy 2 (143832506099); `rerun_seq.sh` waiting on runs 46927633272 (T2-zeta23 4, O-plane5 4) and 46937776740.

## Bottleneck (and what a yes/no changes)
- External (top priority, PROMPT 11): O122 (FreeIsing) had 10 of 13 readings closed only modulo the uniqueness of the d-regular tree and the free-product normal form, both missing in Mathlib. Yes → O122's closures hold with no hypothesis and the general tree lemma is available to any outside result on regular trees; no → O122 stays NOT DONE on two named Mathlib gaps.

## What we did
1. **O122 (FreeIsing) bridges** (`runs/2026-12-03T0028Z/O/ising/TreeCore.lean`, `Tree.lean`; axioms propext, Classical.choice, Quot.sound; compiled against the frozen challenge and run 2228Z's closure):
   - `IsingTree.exists_equiv`: a tree `G` on any vertex type whose neighbour sets are all in bijection with `Fin d` has an equivalence with the frozen `TreeVertex d` carrying `treeAdj` to `G.Adj` (uniqueness of the d-regular tree; the walk spelled by a reduced word is a path, via `IsAcyclic` path uniqueness and `Walk.concat_inj`).
   - `ClosureIsingTree.bridgeA`, `bridgeB` (Reader A's `encard`, Reader B's cardinal degree), `bridgeC` (Reader C's Cayley graph of the free product of d copies of ℤ/2: a reduced word goes to the product of its letters reversed; bijective by Mathlib's normal form `Monoid.CoprodI.Word.equiv`).
   - The ten readings with no hypothesis: `ising_A_readingMain`, `ising_A_readingPositive`, `ising_A_readingStrictConverse`, `ising_B_readingMain`, `ising_B_readingPositive`, `ising_B_readingConverse`, `ising_B_readingFreeIsingExists_below`, `ising_C_reading_equivalence`, `ising_C_reading_positive`, `ising_C_reading_converse` (axioms: the frozen theorem's `sorry` only, replaced by OpenAI's proof in the replay).
2. **O121 (AffineBernstein) `CurveBridge`** (`runs/2026-12-03T0028Z/O/affine/CurveBridge.lean`, written by an Opus closure writer against `CURVE_TASK.md`, compiled and axioms checked here): `ClosureAffineCurve.curveBridge` (standard axioms); readings `affine_A_readingMain`, `affine_A_readingInParticular`, `affine_B_readingMain`, `affine_B_readingInParticular` outright. O121 now 6/6.
3. **O123–O125 read and closed** (families 095, 177, 365; brief 962f7d4 alone, readings 49afef3 alone, three Opus closure writers, every closure re-compiled here): rows in `validation/EXTERNAL_O.md`.
   - O123 nonspectrahedral hyperbolicity cone: Theorem 1.1 closed 3/3 (19 closures); Corollary 1.2 (degree 16) modulo `DetXDivides`, `SameCone`; undisclosed minor coverage gap.
   - O124 coboundary expanders: Theorem 1.1 closed 3/3; dimensions 1, 2 disclosed.
   - O125 scalar conductivity: Theorem 1.1 closed 3/3 modulo `DensityBridge`; Corollary 1.2 undisclosed coverage gap.
4. **Verdicts from replays:** O118 DONE (statement level; O-bernoulli7 PASSED with leanchecker 4/4); O117 replay PASSED, still NOT DONE (Loewner bridges). Replays dispatched: O-freeising and O-affinebernstein with the new modules; O-hypercone, O-coboundary, O-conductivity; drift of the three new Readings modules.

## Measure
- Target O: families read 122 → 125; reading theorems closed outright this run: 14 earlier-conditional (O121 4, O122 10) + O123 19 closures, O124 3 + O125 0 outright (9 modulo one named bridge); DONE 34 → 35 (O118); statement mismatches 0; undisclosed coverage gaps +2 (O123 Corollary 1.2, O125 Corollary 1.2).
- General tools: uniqueness of the d-regular tree and C¹ infinite gluing with additive length, both absent from Mathlib, now available to any outside result.

## Ever-improving (annex LIV)
- This run named its readings module `Readings.hyperbolic`, already used by O52's line (caught by hand before dispatch; renamed `Readings.hypercone`). Root cause: nothing checks module names across the manifest, and `drift.yml` selects readings by module name. Fix: `scripts/external/check_manifest.py` (one path per module name, every extra file present, unique line names), run by `external.yml`'s list job; negative control: the collision is reported. Check by a later run: the next new manifest lines pass the lint, and a collision fails the list job.
