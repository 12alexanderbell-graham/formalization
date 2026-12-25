# Run 2026-12-25T0427Z

Scheduled. Lock holder from 04:30Z (no `LOCK` at start; `EXTERNAL_LOCK`: none); released by the last commit.

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: parts 2 and 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176, FunctionFieldBSD): pieces (v3) and (v4) of the universe route, done for
reader A, and with them reader A's Ш claim closed at every universe; the tools are general (the Tate and ShaAV readers
and reader B need the same link).

**What a scientist can now trust without checking, that they could not before:** that blind reader A's Ш claim for
OpenAI's FunctionFieldBSD (for a global function field `K` over a finite field, in ANY universe, and reader A's abelian
variety `A` over it, `Ш(A/K)` is finite) follows from OpenAI's frozen `TheoremA`: **`FFBSDShaAUniv.reading_ffbsd_sha_A_univ`**,
the statement of `ReaderFFBSDA.reading_ffbsd_sha` at every universe, axioms `[propext, Classical.choice, Quot.sound]`,
compiled at OpenAI's pin against the O-ffbsd-b build (`O/ffbsd/universe/axioms_univ.txt`). Until this run it was
proved at `Type` only (CI: `UNIVERSE-SPECIALIZED`). Behind it, general tools with no counterpart in Mathlib at the pin:
the universe lift of schemes preserves pullbacks over an affine base (**`FFUniv.preservesLimit_cospan`**; its essential
image is exactly the small schemes) and reflects properness, separatedness, closed immersions, universal closedness, local
finite type, integrality and geometric integrality (**`isProper_of_lift`**, `geometricallyIntegral_of_lift`, …); group
objects over a lifted base lower by representability (`grpLower`); reader A's abelian variety over `K` is the lift of
**`FFUniv.lowerAV e A`** over `K₀ ≃ K` in the smaller universe, with its global and local points, Galois groups, places,
completions and local embeddings matched (`ptsEquivLower`, `galEquivU`, `continuous_galEquivU_symm`, `placeEquivU`,
`kvEquivU` with the general `continuous_of_valued_eq`, `localEmbU`), so **`FFUniv.finite_sha_of_lower`**: `Sha A` injects
into `Sha (lowerAV e A)`. 85 declarations in the `FFUniv` modules plus the assembly, standard axioms, no `sorry`.

**Weakest unchecked step behind it:** the CI's independent compile and statement-level coverage count of the assembly
(coverage-only 51735606470 at 34c1f509; expected `COVERAGE 1/6`, reader A's Ш now closed) has not been read; the local
compile at the pin is the only check so far. The FunctionFieldBSD row stays **NOT DONE**: reader B's Ш claim (same tools,
its `CurveData`), both rank claims (background facts and universe) and the leading claims remain.

## Environment

Repository reachable (session clone; `add_repo` is not a tool of this session; `git fetch` and `start_run.sh` moved
`main` to origin/main). Lean: elan by `start_run.sh`; pin environment `/home/claude/ext/pin` by `pin_env.sh` from a
two-file directory (toolchain `v4.34.1`, manifest with Mathlib `d13f23b7…` = Mathlib tag v4.34.1), about 4 minutes with
the Mathlib cache. The `FFUniv` modules are Mathlib only; the final assembly was compiled against the O-ffbsd-b build
fetched from CI artifact (`fetch_build.sh`, 1 GB, about 2 minutes; each compile in that environment about 4 minutes).
8 GB container, one compile at a time; each `FFUniv` module 25-70 s. CI working.

## CI read by run and job ID

1. Coverage-only 51718350882 (f9f1deee), job 159878990776: run 0227Z's first eight `FFUniv` modules 0 non-standard;
   `COVERAGE 0/6` (readers A's and B's Ш `UNIVERSE-SPECIALIZED`), as expected (the red status is the coverage count).
2. Coverage-only 51719115125 (5f30b2b3), job 159881453309: all eleven `FFUniv` modules of runs 0027Z-0227Z
   (`BaseULift` included) 0 non-standard; `COVERAGE 0/6`, as expected.
3. Judge 51702020991 (7518e3ee, run 0027Z's final): success. Judge 51719184404 (1cac7d03, run 0227Z's final): every job
   green but `work`, still running at 05:25Z.
4. Coverage-only dispatched this run: 51728535035 (26aab8d5, six modules), 51730816685 (f4708ae9, eight),
   51731458167 (712663a7, nine), 51732702479 (817c877e, ten), 51735606470 (34c1f509, final: all twelve new modules,
   `FFBSDShaAUniv` included).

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

10. **`ComplLower.lean`**: **`continuous_of_valued_eq`** (general tool: a valuation-preserving ring isomorphism of
    valued rings is continuous; Mathlib's `hasBasis_nhds_zero` with `exists_div_eq_of_unit`), `withValEquivU`,
    **`kvEquivU`** (`UniformSpace.Completion.mapRingEquiv`), `kvEquivU_toKv`, `kvsEquivU`, `galvEquivU`, **`localEmbU`**,
    `localEmbU_emb`, **`localEmbU_over`** ((v4b)).
11. **`ShaLower.lean`** ((v4c), in the pattern of run 2027Z's `FFBSDShaT4`): `mksEquiv`, `galPts_mksEquiv`,
    `locEquiv`, `locPush_locEquiv`, `galLoc_locEquiv`, `cocLower`, `locTriv_cocLower`, **`shaLower`**,
    **`shaLower_injective`**, **`finite_sha_of_lower`**. One `whnf` timeout: `rw [map_sub]` in a goal over the lowered
    variety's local points; the explicit `map_sub (locEquiv …) a b` used as a hypothesis passed at once.
12. **`ShaAUniv.lean`**: **`FFBSDShaAUniv.reading_ffbsd_sha_A_univ`** (`FFUniv.lower`, `Lowered.hconst`,
    `FFBSDShaA.reading_ffbsd_sha_A`, `finite_sha_of_lower`); compiled with `pin_compile.sh` against the O-ffbsd-b build
    fetched from CI (`fetch_build.sh`, 3,672 oleans), this run's `FFUniv` oleans first on the path.

Manifest line O-ffbsd-b extended with the twelve modules (`check_manifest.py` OK).

## Measure

Universe-route pieces checked: (v1), (v2) → (v1)-(v4) for reader A. FunctionFieldBSD reading claims proved at their
stated universe from OpenAI's frozen theorem: 0/6 → 1/6 by the local compile (reader A's Ш; CI count pending,
51735606470).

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
