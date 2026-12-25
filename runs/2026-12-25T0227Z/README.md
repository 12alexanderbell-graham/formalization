# Run 2026-12-25T0227Z

Scheduled. Lock holder from 02:33Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): piece (v2) of the universe route, the general tool
that every FunctionFieldBSD closure (and the Tate and ShaAV readers) lacks to reach the readers' statements at every
universe.

**What a scientist can now trust without checking, that they could not before:** that a scheme in any universe which is
quasi-compact and locally of finite type over `Spec R` with `R` small (for example an abelian variety over a countable
field such as a global function field) is, up to isomorphism, the universe lift of a scheme in `Scheme.{0}`, and that
this lift is a fully faithful functor `Scheme.{v} ⥤ Scheme.{max v w}` sending `Spec R` to `Spec (ULift R)`:
**`FFUniv.mem_essImage_of_finiteType`**, **`FFUniv.fullyFaithfulSchemeLift`**, **`FFUniv.schemeSpecIso`**. Mathlib
at the pin has no universe lift or lowering of schemes, locally ringed spaces or commutative rings (searched by run
0027Z). 82 declarations of this run, axioms `[propext, Classical.choice, Quot.sound]` or fewer
(`O/ffbsd/universe/axioms.txt`), no `sorry`, compiled locally at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b).

**Weakest unchecked step behind it:** none inside these modules (all kernel-checked locally; CI coverage-only 51718350882
at f9f1deee, and the final coverage-only run named in `STATE.md` with `BaseULift`, are the second compile). The FunctionFieldBSD row stays **NOT DONE**: the readers' claims are still proved at
`Type` only, because pieces (v3) (moving the group structure, properness, geometric integrality along the lowering) and
(v4) (points and Ш, the rank) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md` are not done, and the two background
facts of reader A's rank claim (convergence, integrality) are unproved. `COVERAGE 0/6` expected.

## Environment

Repository reachable (session clone; `add_repo` is not a tool of this session, `git fetch` moved `main` to
origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by `pin_env.sh` from a two-file
directory (toolchain `v4.34.1`, manifest with Mathlib `d13f23b7…`), about 3 minutes with the Mathlib cache. These
modules are Mathlib only, so no OpenAI build was needed. 8 GB container, one compile at a time. CI working.

## CI read by run and job ID

1. Coverage-only 51698087939 (a7bf3cc0), job 159812860983 `coverage (O-ffbsd-b)`: `Closure.FFBSDRankA` 11 declarations,
   0 non-standard; every module standard axioms; `COVERAGE 0/6` (readers A's and B's Ш `UNIVERSE-SPECIALIZED`), as
   expected (the red status is the coverage count).
2. Coverage-only 51701956494 (9dc94413), job 159825650543: the three `FFUniv` modules of run 0027Z (10, 15, 28
   declarations) 0 non-standard; no module with a non-standard axiom.
3. Judge 51687259331 (eecc4ded): success. Judge 51702020991 (7518e3ee, run 0027Z's final): every job green but `work`,
   still running at 03:40Z.
4. Coverage-only 51718350882 dispatched at f9f1deee with the seven new modules; a final one with `BaseULift` too (id in `STATE.md`, step 1).

## Work (`O/ffbsd/universe/`, general tools, Mathlib only)

1. **`MapULift.lean`**: the lift of a morphism of locally ringed spaces (`liftHom`; stalk maps are the lifts of the
   stalk maps through `stalkIsoL`, `stalkMap_liftPHom`); **`liftFunctor : LocallyRingedSpace.{v} ⥤
   LocallyRingedSpace.{max v w}`** (functor laws by `rfl`), **`fullyFaithfulLiftFunctor`** (preimage `preHom`;
   `map_preimage`, `preimage_map` by `rfl`).
2. **`SpecULift.lean`**: `specComp R : liftLRS (Spec R) ⟶ Spec (ULift R)` (unit of the Γ-Spec adjunction, then `Spec`
   of the lifted global-sections isomorphism); on points `y ↦ comap ULift.ringEquiv y.down` (`specComp_base_apply`),
   a homeomorphism; every stalk map an isomorphism (`isIso_stalkMap_specComp`: both stalks are localizations of
   `ULift R` at the same prime, `isLocalization_ulift`); **`specIso`**.
3. **`SchemeULift.lean`**: lifts of open immersions are open immersions; **`liftScheme`** (charts from `specIso`);
   **`schemeLift : Scheme.{v} ⥤ Scheme.{max v w}`**, **`fullyFaithfulSchemeLift`**, **`schemeSpecIso`**.
4. **`HomeoSheaf.lean`**: sheaves and stalks along a homeomorphism between spaces of different universes
   (`homeoOpens` a dense subsite, `isSheaf_homeo`, `homeoStalkIso`).
5. **`LowerULift.lean`**: **`lowerLRS`** of a locally ringed space whose points and rings of sections are `v`-small
   (points `Shrink X`, sections `Shrink`-ed; sheaf condition reflected through `CommRingCat.uliftFunctor`; stalks
   local through `shrinkStalkIso`); **`liftLowerIso : liftLRS (lowerLRS X) ≅ X`**.
6. **`LowerScheme.lean`**: the lift reflects open immersions; **`lowerScheme`** (charts `Spec (Shrink Γ(X, V))` from
   affine opens, by full faithfulness); **`liftLowerSchemeIso`**, `mem_essImage_schemeLift`.
7. **`SmallScheme.lean`**: a small cover by affine opens with small rings gives small points
   (`small_of_affineCover`) and small sections over every open (`small_sections_of_affineCover`, through basic opens
   and the sheaf condition); **`mem_essImage_of_finiteType`** (quasi-compact, locally of finite type over `Spec R`,
   `R` small).
8. **`BaseULift.lean`** (first step of (v3)): `specLiftIso` (`Spec R ≅ schemeLift.obj (Spec R₀)` along `R₀ ≃+* R`),
   `mem_essImage_of_isProper` (proper over a small affine base), `lowerOver` (the structure map lowered by full
   faithfulness).

Each module compiled after one to nine attempts; about 70 minutes in all for a piece the route sized "1-2 runs; the
least certain piece".

## Annex LIV

Pattern (most of this run's failed compiles): a statement elaborates, but `rw` reports "motive is not type correct"
or instance search fails, because two types or terms agree only by unfolding (`↑(liftLRS Y).toTopCat` against
`ULift Y`; `y.down` for `y` of the former; `PresheafedSpace.Hom.stalkMap f.toHom` against `LocallyRingedSpace.Hom.stalkMap
f`; a stalk at `y` against one at `up (downPt y)`). Remedies that worked every time, now a PROMPT working note: name the
bridge once (`downPt`, `upPt`, `stalkIsoL`) so every later statement is syntactically typed; prove composition and
conjugation patterns over variables (`chain4`, `isLocalHom_of_comm`) and close concrete goals with `exact` (default
transparency); pass an instance that search misses with `@` (`@Functor.map_isIso … hf`,
`@LocallyRingedSpace.IsOpenImmersion.comp _ _ _ f hf g hg`); chain equalities of points by `congrArg`, not `rw`.
Experiment for later runs: do (v3)/(v4) need no `rw` across the lift's carriers when written with these names?
Run 1427Z's sizing note: positive again (sized from the library, the piece took one run). Run 0027Z's note (a variable
curve): not tested this run (no closure assembled).

## Next step

See `STATE.md`, "Exact next step".
