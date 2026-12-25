# Run 2026-12-25T0427Z

Scheduled. Lock holder from 04:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): piece (v3) of the universe route, done, and the first
pieces of (v4): the general tools every FunctionFieldBSD closure (and the Tate and ShaAV readers) lacks to reach the
readers' statements at every universe.

**What a scientist can now trust without checking, that they could not before:** that reader A's abelian variety over a
field `K` in any universe, with `K ≃ K₀` for `K₀` in a smaller universe, is (up to isomorphism over `Spec K`) the universe
lift of an abelian variety over `K₀` in reader A's own sense (group object, proper, geometrically integral, integral,
locally Noetherian): **`FFUniv.lowerAV`**, **`FFUniv.overIso`**; that its points over any compatible algebra are A's
points as groups, naturally in the algebra and Galois-equivariantly (**`FFUniv.ptsEquivLower`**,
**`ptsEquivLower_ptsMap`**, **`ptsKs_galPts`**, with `ksEquivU`, `galEquivU`, `continuous_galEquivU_symm`); and, as
general tools with no counterpart in Mathlib at the pin, that the universe lift of schemes preserves pullbacks over an
affine base (**`FFUniv.preservesLimit_cospan`**; its essential image is exactly the small schemes,
`mem_essImage_iff_small`) and reflects properness, separatedness, closed immersions, universal closedness, local finite
type, integrality and geometric integrality (**`isProper_of_lift`**, `isSeparated_of_lift`, `isClosedImmersion_of_lift`,
`universallyClosed_of_lift`, `locallyOfFiniteType_of_lift`, `isIntegral_of_lift`, `geometricallyIntegral_of_lift`), and
that group objects over a lifted base lower by representability (`grpLower`, `ptsMulEquiv`). 60 declarations, axioms
`[propext, Classical.choice, Quot.sound]` (`O/ffbsd/universe/axioms.txt`), no `sorry`, compiled locally at OpenAI's pin
(Lean 4.34.1, Mathlib d13f23b).

**Weakest unchecked step behind it:** none inside these modules (all kernel-checked locally; CI coverage-only
51731458167 at 712663a7 is the second compile). The FunctionFieldBSD row stays **NOT DONE**: the readers' Ш claims are
still proved at `Type` only, because (v4b) (completions and local embeddings along `e`) and (v4c) (the cocycle map
`Sha A → Sha (lowerAV e A)` and its assembly with `FFBSDShaA.reading_ffbsd_sha_A`) are not done
(`runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`, status line of this run). `COVERAGE 0/6` expected.

## Environment

Repository reachable (session clone; `add_repo` is not a tool of this session; `git fetch` and `start_run.sh` moved
`main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by `pin_env.sh` from a
two-file directory (toolchain `v4.34.1`, manifest with Mathlib `d13f23b7…` = Mathlib tag v4.34.1), about 4 minutes with
the Mathlib cache. Mathlib only, no OpenAI build. 8 GB container, one compile at a time; each module 25-70 s. CI working.

## CI read by run and job ID

1. Coverage-only 51718350882 (f9f1deee), job 159878990776: run 0227Z's first eight `FFUniv` modules 0 non-standard;
   `COVERAGE 0/6` (readers A's and B's Ш `UNIVERSE-SPECIALIZED`), as expected (the red status is the coverage count).
2. Coverage-only 51719115125 (5f30b2b3), job 159881453309: all eleven `FFUniv` modules of runs 0027Z-0227Z
   (`BaseULift` included) 0 non-standard; `COVERAGE 0/6`, as expected.
3. Judge 51702020991 (7518e3ee, run 0027Z's final): success. Judge 51719184404 (1cac7d03, run 0227Z's final): every job
   green but `work`, still running at 05:25Z.
4. Coverage-only dispatched this run: 51728535035 (26aab8d5, six modules), 51730816685 (f4708ae9, eight),
   51731458167 (712663a7, final, all nine new modules).

## Work (`O/ffbsd/universe/`, Mathlib only; one module per piece)

1. **`PullbackULift.lean`** (general tool): `small_of_iso`, `small_sections_of_iso`; **`mem_essImage_iff_small`**;
   `mem_essImage_of_openCover`; `small_top_pullback` (global sections of a pullback of affine schemes with small rings
   are small: a tensor product); **`mem_essImage_pullback`** (Mathlib's `openCoverOfLeftRight` of the two affine covers);
   `isAffine_schemeLift`; **`preservesLimit_cospan`** (Mathlib's `createsLimitOfFullyFaithfulOfIso`).
2. **`GrpULift.lean`** (general tool): `overLift j : Over S₀ ⥤ Over S`, fully faithful; **`grpLower`** (Mathlib's
   `GrpObj.ofRepresentableBy`; Mathlib's `yonedaGrpObjIsoOfRepresentableBy` needs the presheaf in the hom universe, so
   the group isomorphism of points **`ptsMulEquiv`** is proved by hand, `MonObj.comp_mul`).
3. **`PropULift.lean`** (general tool): `homeoLift`, `lift_base_eq`, `isClosedMap_of_lift`,
   **`universallyClosed_of_lift`**, **`isIntegral_of_lift`** (irreducible through the homeomorphism, reduced stalk by
   stalk through `stalkIsoL`), **`geometricallyIntegral_of_lift`** (a fibre over `Spec K` lifts to one over
   `Spec (ULift K)`).
4. **`FiniteTypeULift.lean`** (general tool): `isOpenImmersion_schemeLift_map`, **`locallyOfFiniteType_of_lift`** (on
   the affine cover of the source the lift's ring map is `ULift` of the ring map, by `rfl`).
5. **`SeparatedULift.lean`** (general tool): **`isClosedImmersion_of_lift`** (`stalkMap_liftPHom`),
   **`isSeparated_of_lift`** (the lift of the diagonal is the diagonal up to `pullbackComparison`),
   **`isProper_of_lift`**.
6. **`AVLower.lean`** (row O176): `baseIso`, `exists_lower`, `lowX`/`lowF`/`lowE`, **`overIso`**, **`lowerAV`**,
   **`ptsLower`**. Local Noetherianity from `LocallyOfFiniteType.isLocallyNoetherian` over `Spec K₀`.
7. **`SpecNat.lean`** (general tool): `specComp_naturality` (Γ-Spec unit naturality and Mathlib's `Spec_Γ_naturality`),
   **`schemeSpecIso_naturality`**, **`specLiftIso_naturality`**; reader A: `ptsObjIso`, `precompMulEquiv`, `overIsoAV`,
   **`ptsEquivLower`**, `ptsObjIso_ptsMap`, **`ptsEquivLower_ptsMap`**.
8. **`GalLower.lean`**: `algKsU`, `isSepClosure_KsU`, **`ksEquivU`**, `ksEquivU_alg`, `ksEquivU_comp`, **`galEquivU`**,
   `galEquivU_apply`, **`ptsKs`**, **`ptsKs_galPts`**.
9. **`PlaceLower.lean`**: **`placeEquivU`**, **`continuous_galEquivU_symm`** ((v4a)).

Manifest line O-ffbsd-b extended with the nine modules (`check_manifest.py` OK).

## Measure

Universe-route pieces checked: (v1), (v2) → (v1), (v2), (v3), and of (v4): points, Galois action, places, continuity
((v4b), (v4c) open). FunctionFieldBSD reading claims closed outright 2/9 unchanged (CI counts 0/6: universe).

## Annex LIV

- Experiment (a) of STATE step 7 (run 0227Z's note: name the bridges; patterns over variables, then `exact`): positive.
  Every remaining failure of this run's compiles but plain naming errors was a `rw` whose motive crossed two spellings
  of one object (`Over.mk (lowF e A)` against `(lowerAV e A).X`; `Spec (CommRingCat.of (ULift R))` against
  `Spec (CommRingCat.uliftFunctor.obj R)`; `abbrev overLift` unfolded by `reassoc_of%`), each fixed at once by a named
  one-spelling copy (`overIsoAV`), `congrArg`/`Eq.trans` steps, or `Category.assoc` with its first argument given.
  Recorded as this run's working note in PROMPT.md.
- Experiment (e) (run 1427Z's sizing note): positive again: (v3), sized "the least certain piece", took about 50
  minutes once the library was searched (`createsLimitOfFullyFaithfulOfIso`, `GrpObj.ofRepresentableBy`,
  `HasRingHomProperty.iff_of_source_openCover`, `openCoverOfLeftRight`); the same search sized (v4b) at the pin
  (no cross-ring continuity lemma for `WithVal`; Mathlib's own proof pattern `IsEquiv.uniformContinuous_equiv`).
