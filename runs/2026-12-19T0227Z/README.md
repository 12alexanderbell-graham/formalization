# Run 2026-12-19T0227Z (scheduled; lock holder from 02:30Z)

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science without outside verification, demonstrated end to end. This run: external test, target O (part 2: the system on AI science it did not produce; part 3: what the gates catch).

**What a scientist can now trust without checking, that they could not before:** OpenAI's three-manifold (O143) has a fundamental group with no proper cocompact isometric action on any nonempty proper CAT(0) space, at every base point, as blind reader B stated the manuscript's CAT(0) corollary. This is now machine-checked from OpenAI's Lean with no open hypothesis (`CPCat0.closure_B_reading_no_cat0_action_outright`, standard axioms, compiled at OpenAI's pin). OpenAI's release has no Lean statement of this corollary; its library proves the underlying group obstruction only for spaces where every two points lie on a bi-infinite straight line, which a general CAT(0) space need not satisfy. This run removed that hypothesis and proved the one other input the library lacks: the fiber classes have infinite order.

**Weakest unchecked step:** for O143, the five open claims: two need the metric Cartan–Hadamard theorem (no locally CAT(0) metric, reader A's strong obstruction), two need theory of metrics without focal points, and one is reader C's reading, which is refuted. Overall: unchanged, the 252 declarations of the five kernel-heavy OpenAI lines that only nanoda has checked.

Environment: repository reachable; no `add_repo` tool in this session, so the existing clone was used (a stale local `main` was moved to origin/main by `git checkout -B main origin/main`, as `start_run.sh` describes). Lean 4.35.0 (elan). The pin environment (Lean 4.34.1, Mathlib d13f23b) was rebuilt at `/home/claude/ext/pin` with `pin_env.sh`. CI working. openai/math was read only through our CI build artifacts (`fetch_build.sh`: O-conjpoints from 50422922085, plus O-anderson, O-hotspots, O-hochschild and O-slelower from 50108226397).

## What we did

1. **CI (STATE step 1):** nothing was pending.
2. **O143 CAT(0) corollary, reader B (STATE step 2).** Three files, all compiled at the pin with standard axioms (`runs/2026-12-19T0227Z/O/conjpoints/`):
   - `Cat0Axis.lean` (`Closure.CPCat0Axis`). `hyp_use.py` (below) showed that OpenAI's `cyclic_shear_obstruction` uses its line hypothesis `hs` twice, both times to give `exists_minimizing_axis` a line through a minset point `p` and its image. `exists_axis` builds that axis from geodesic segments and the CN inequality alone (Bridson–Haefliger II.6.8). The axis point at time `t` is the unique point between `f⁻ᴺp` and `fᴺp` at distance `t + NL` from `f⁻ᴺp`. Uniqueness of such points comes from CN (`btw_unique`), and the orbit distances from the library's `minimizing_zpow_dist_pair`. `cnOf` turns reader B's `IsCAT0` into the library's `CNMidpoint`. **`shear_obstruction_cat0`** is the library's obstruction on every proper space that is CAT(0) in reader B's sense; the rest of its proof is the library's lemmas (`commuting_common_minimum`, `axisShift_*`, `centralizer_line_distance`). About 15 minutes, 280 lines.
   - `Cat0Closure.lean` (`Closure.CPCat0Closure`): **`no_proper_cocompact`**. Take any group with OpenAI's shear configuration of two infinite-order elements. It has no proper cocompact isometric action on a nonempty proper CAT(0) space, because:
     - minimal displacement is attained (library `NoNPC.displacement_attains_minimum`, with the action, `ProperlyDiscontinuousSMul` and cocompactness built from reader B's `ProperCocompact`);
     - in a proper action, an element of infinite order fixes no point (`no_fixed_of_infinite`).

     `closure_B_reading_no_cat0_action` then gives reader B's reading for OpenAI's `GluedConstruction.Manifold`, using yesterday's bridges, `actual_loop_relations`, and a base-point change along a path. Its only input was the named Prop `FiberInfiniteOrder`.
   - `FiberOrder.lean` (`Closure.CPFiberOrder`): **`fiberInfiniteOrder`**. OpenAI's library proves only `fiberClass_ne_one`. Here the `n`-th power is the class of the fiber geodesic run `n` times:
     - `geodesic_scale`: an affine time change of a frozen geodesic is a frozen geodesic, from `alongDerivative` and `connectionBilin`;
     - `velocity_scale`: the velocity scales by `k`;
     - `circle_pow`: `circleClass ^ n` is the class of `t ↦ 6nt`, by a straight-line homotopy of lifts to `ℝ` (`liftHomotopy`);
     - `pair_pow`.

     The library's `closedGeodesic_essential` (a closed geodesic of a metric without conjugate points is not null-homotopic) then applies. Result: **`closure_B_reading_no_cat0_action_outright`**. About 35 minutes, 270 lines.
3. **Library searches recorded** (`lib_search_queue.py` rows; artifacts hold only the solution's import closure):
   - **O39**: OpenAI defines `PurePoint` and proves only "complete eigenbasis ⇒ pure point", with no eigenbasis theorem.
   - **O77**: the library proves interior regularity of weak Neumann eigenfunctions (`weak_eigenfunction_representative`) but not boundary regularity, so the gap narrows to boundary regularity.
   - **O54**: `WeakAlgebra.closure_wstar` needs a predual that `H →L[ℂ] H` lacks in Mathlib, so reader C's blocker stands.
   - **O117**: every library statement takes `IsOrdinaryChordalSLE` as a hypothesis.

   Rows updated in `validation/EXTERNAL_O.md`.
4. Manifest O-conjpoints + `Closure.CPCat0Axis`, `Closure.CPCat0Closure`, `Closure.CPFiberOrder`. Replays: 50433694938 (first two modules) was cancelled as superseded; **50434494902** has all three (CI section). After that dispatch, `Cat0Axis.lean`'s module docstring gained the words "general tool" (comment only), so that `tool_index.py` lists it.

## O143: what stays open

The expected coverage is 7/12: readers A and B thm_main and abstract, reader A's two sentences, and reader B's CAT(0) action. Five claims stay open:
- Reader B's `reading_no_local_cat0` (no locally CAT(0) length metric). A proof needs the metric Cartan–Hadamard theorem (the universal cover of a compact locally CAT(0) length space is CAT(0), Bridson–Haefliger II.4.1). That theorem is not in Mathlib or the release; with it, `no_proper_cocompact` would finish the claim.
- Reader A's `reading_thm_main_strong_obstruction`: its action conjunct should follow by the same argument (reader A's `IsCAT0On` gives the CN inequality at `t = 1/2`; not done), but its local-CAT(0) conjunct needs the same theorem.
- Readers A's and B's no-focal-points readings: no Lean statement in the release. The library's argument rests on CN, which a metric without focal points does not give.
- Reader C's reading: refuted on 2026-12-03 (a reader defect).

## Annex LIV

- **Before calling a library theorem's hypothesis too strong for a reading, list where its proof uses it: `scripts/external/hyp_use.py`.** The CAT(0) corollaries were filed on 2026-12-03 as disclosed gaps, and yesterday's plan worried that `cyclic_shear_obstruction` needs lines through every two points. The proof term used that hypothesis at one lemma call, and replacing that call closed the reading. Usage: `lib_probe.sh -p <thm> > probe.txt; python3 scripts/external/hyp_use.py probe.txt <thm>`. It prints each binder of the theorem's value, its number of uses, the library constant applied around each use, and UNUSED binders. Control: `hyp_use.py --control` (a planted term with one use of `hs`) PASSES. On `cyclic_shear_obstruction` it reports `hs: 2 use(s)`, both in `exists_minimizing_axis`. Experiment: a later adjudication that calls a library hypothesis too strong records the `hyp_use.py` output.

## CI

- 50433694938: cancelled (superseded by 50434494902).
- **50434494902: replay PASSED** (match, standard axioms in every closure module including `CPCat0.closure_B_reading_no_cat0_action_outright`, nanoda OK), **COVERAGE 6/12 → 7/12** (adds `ReaderB.Conj.reading_no_cat0_action` by `CPCat0.closure_B_reading_no_cat0_action_outright`), read 03:16Z; **leanchecker 4/4 PASSED** (read 03:24Z). So reader B's CAT(0) closure is checked by two kernels.
