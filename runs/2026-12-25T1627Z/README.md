# Run 2026-12-25T1627Z

Scheduled. Lock holder from 16:28Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): reader B's pullback of étale sheaves now moves along the universe
change, so reader B's Tate claims, proved at universe 0, are one step closer to every universe.

**What a scientist can now trust without checking, that they could not before:** that pulling étale abelian sheaves
back along any morphism of schemes `g : Y₀ ⟶ Z₀` commutes with moving the schemes (and the coefficients) to a larger
universe, for reader B's own `pull`:

* **`UnivPullLift.pullLiftIso`** / `TestPull.pullLiftB g : liftSh Z₀ ⋙ pull (L.map g) ≅ pull g ⋙ liftSh Y₀`, for
  every `g` between schemes of universe `v` (`L = schemeLift`, `liftSh = UnivEtaleSheaf.liftSh`), at reader B's
  universe 0 too (`pullLiftB0`); the isomorphism is the mate of the push square, so it is compatible with the two
  adjunctions `pull ⊣ push` (what `constMap`, `gmMap` and `pullH` are built from);
* the general tools behind it, all Mathlib only:
  **`UnivUlPull.isIso_mate_sqU`** (for ANY site map and ANY left adjoints, pullback of sheaves commutes with
  `sheafCompose U` when `U` preserves sheafification and left Kan extensions: a statement Mathlib does not have);
  `UnivEtLift.liftEt` (the universe lift on the small étale site is a dense subsite) and **`midInv`** (the inverse
  of the chain of sheaf equivalences is restriction along `liftEt`: `(chain.inverse F)(U) = F(L U)`);
  **`UnivBaseLift.preservesLimit_cospan'`** (the universe lift of schemes preserves every pullback; FFUniv's version
  needed an affine base) and `bcLift` (base change of étale schemes commutes with the lift);
  `UnivPushLift.isIso_pullSq` (the chain's pull square is an isomorphism, as an iterated mate);
* **`UnivPullHLift.pullH_lift`**: reader B's `pullH g φ` on cohomology, moved along the lift (`extEquivLift`, then
  `liftZZ`), is the same construction on the lift (`pull (L.map g)` applied, then `θ ≫ liftSh φ`), precomposed with the
  comparison `kappaL g` of the constant sheaves (the lift of reader B's `constMap g`).

Axioms `[propext, Classical.choice, Quot.sound]` for all 57 declarations of the five general modules
(`O/tate/universe/axioms.txt`), the 6 of `UnivPullHLift` (`axiomsH.txt`) and `pullLiftB`, `pullLiftB0`
(`TestPull_out.txt`); local compile at OpenAI's pin
(toolchain v4.34.1, Mathlib d13f23b7).

**Weakest unchecked step behind it:** the CI compile of this run's six modules at the pin (coverage-only
**51822864759** at d3fc956d, line O-tatediv-b); and, for `pullH` itself, `kappaL g = constMap (L.map g)` (the
lift's comparison of constant sheaves is reader B's own), not proved yet.

Row O176 stays **NOT DONE**. No new DONE is possible on it until STATE open question 1 is answered (excerpt check).

## Environment

Repository reachable (session clone at a detached head; `add_repo` is not a tool of this session; `start_run.sh` moved
the stale local `main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by
`pin_env.sh` from a two-file directory (toolchain `v4.34.1`, Mathlib d13f23b723b8, cache, about 3 minutes); the
Mathlib-only chain FFUniv … UnivKummerLift (25 modules, about 20 minutes) and reader B's reading module (about
12 minutes) compiled locally with `chain_build.sh`. 8 GB, 2 cores. CI working.

## CI read by run and job ID

1. Coverage-only **51804628114** (c7263a99, O-tatediv-b with run 1427Z's `UnivGmLift`, `UnivKummerLift`), job
   160155758222, finished 17:07Z (exit 1 = coverage-only marker): `UnivGmLift` 23 and `UnivKummerLift` 5
   declarations checked, 0 non-standard, every other module of the line 0 non-standard; COMPARE OK; kernel skips 0;
   **`COVERAGE 0/2`** as expected (both claims UNIVERSE-SPECIALIZED CONDITIONAL on `SurfaceBridge`).
2. Coverage-only 51820433678 (b57ced71, this run's first five modules): dispatched 17:15Z, cancelled 17:35Z before it
   finished, for:
3. Coverage-only **51822864759** (d3fc956d, O-tatediv-b with this run's `UnivEtLift`, `UnivBaseLift`,
   `UnivPushLift`, `UnivUlPull`, `UnivPullLift`, `UnivPullHLift`): dispatched 17:36Z, running at the end of this run.

## Work: reader B's universe route, piece (u4), the pullback (`O/tate/universe/`)

Route: `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` (status of (u4) updated there). The difficulty the route named:
the chain `liftSh` goes through the affine étale sites, where base change is not defined, and the value lift `ul` is not
an equivalence, so its pull square needed a proof that a mate is an isomorphism.

* `EtLift.lean` (`Closure.UnivEtLift`): `liftEt`, full, faithful; `specLift` (on affine étale objects `liftEt` is
  `liftAE`); `liftEt_isCoverDense`, **`liftEt_isDenseSubsite`**; `midEquiv`, `resLift`, `resAE`, **`midInv`**.
* `BaseLift.lean` (`Closure.UnivBaseLift`): `mem_essImage_of_isOpenImmersion`, `mem_essImage_of_cover`,
  `mem_essImage_pullback'`, **`preservesLimit_cospan'`**, `bc`, `bcLift_nat`, **`bcLift`**, `liftEtU`, `siteMapU`,
  **`siteLift`**.
* `PushLift.lean` (`Closure.UnivPushLift`): `cont_liftEtU`, `resU`, **`chainInvU`**, `isIso_iterated`, `pushB`,
  `pushL`, `resSquare`, `invSquare`, `pushSq`, `pullSq`, **`isIso_pullSq`**, `pushSqUl`.
* `UlPull.lean` (`Closure.UnivUlPull`, imports `Mathlib` only): `isIso_mate_change₁`, `isIso_mate_change₂`, `sqSh`,
  `isIso_mate_sqSh`, `sqLan`, `isIso_mate_sqLan`, `isIso_vComp`, `vComp_app`, `sqU`, **`isIso_mate_sqU`**.
* `PullLift.lean` (`Closure.UnivPullLift`): `isIso_hComp`, `pushS`, `sqUl`, `pushSqLift`, `pullBig`, `adjBig`,
  `pullSqLift`, `pullSqLift_eq`, **`isIso_pullSqLift`**, **`pullLiftIso`**.
* `TestPull.lean` (not a module; `TestPull_out.txt`): reader B's `J`, `siteMap`, `push` are ours by `rfl`;
  `pullLiftB`, `pullLiftB0` apply `pullLiftIso` to reader B's `pull g`, `pull (L.map g)`, `adj`.
* `PullHLift.lean` (`Closure.UnivPullHLift`, imports reader B): `pullExt_lift` (general: a pull map on `Ext` moves
  along exact functors commuting up to an isomorphism), `extEquivLift_apply`, `pullLiftB`, `hL`, `kappaL`,
  **`pullH_lift`** (local compile at the pin, 6 declarations standard axioms, `axiomsH.txt`).

How the value-lift half works (`isIso_mate_sqU`): compose the square with the sheafification of the source site. The
composite mate is, after a change of left adjoints (which does not change whether a mate is an isomorphism), the
composite of the mate along the left Kan extensions and the mate along the sheafification of the target site
(`mateEquiv_hcomp`). The first is an isomorphism because `U` preserves the Kan extensions
(`isLeftKanExtension_iff_isIso`), the second is Mathlib's `sheafComposeNatTrans`, an isomorphism because `U` preserves
sheafification. Since every sheaf is a sheafification, the original mate is an isomorphism.

## Measure

Pieces of the TateDivisorsSurface universe route checked: (u1)-(u3) and, of (u4), `ZZ`, `𝔾_m`, `μ_N`, the Kummer
sequence and boundary → the same plus reader B's `pull` along the lift (`pullLiftB`). Open in (u4): `kappaL g =
constMap (L.map g)`, `gmMap`, `muMap` along the lift, then `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`.

## Annex LIV

No new script. PROMPT working note: a mate is an isomorphism iff it is for any other choice of left adjoints
(`isIso_mate_change₁/₂`), and prove such facts over variable categories (on the concrete sheaf categories
`unfold` + `rw [iterated_mateEquiv_conjugateEquiv_symm]` timed out; the same over variables took 2 seconds). Notes
used: run 0627Z's (`rw` in `MorphismProperty` hom goals fails: `bcLift_nat` stated over plain schemes, positive), run
0427Z's (give a lemma its arguments where a type is spelled two ways: `pullSqLift_eq`, positive), run 1227Z's
(`attribute [-instance]` line: positive).
