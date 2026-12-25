# Route: from universe 0 to every universe (readers A and B of FunctionFieldBSD; Tate, ShaAV readers)

Run 2026-12-25T0027Z. Written before any Lean of this route, sized from the library (PROMPT sizing note).

**Status (run 2026-12-25T1027Z):** CI 51760344996 (run 0827Z's rank modules) `COVERAGE 2/6`, as expected. The Tate reader B route is not "the same tools": its claim is about sheaf `Ext` in two universes; its own route is `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md` ((u1)-(u2) of 5 done).

**Status (end of run 2026-12-25T0827Z):** both rank claims done at every universe, modulo the background facts that the universe-0 closures already assumed (`runs/2026-12-25T0827Z/O/ffbsd/universe/`): reader A along `lowerAV` (`RankLowerA.lean`: `lowerChoice`, `lowerFamily`, `h1Equiv`, `localPolyQl_lower`, `lfun_lower`, `rankAK_lower`; `RankAUniv.lean`: **`FFBSDRankAUniv.reading_ffbsd_rank_A_univ_of_conv`**), reader B along `lowerCurve` (`RankLowerB.lean`: `inB_congr`, `frob_congr`, `lowerTateG`, `lfun_lowerB`, `rank_lowerB`; `RankBUniv.lean`: **`FFBSDRankBUniv.reading_ffbsd_rank_B_univ_of_conv`**). Next: the ShaAV reader A (number field, `AlgebraicClosure`, infinite places) and the Tate readers. CI: run 0427Z's 51735606470 `COVERAGE 1/6` and run 0627Z's 51747153065 `COVERAGE 2/6`, as expected. The ShaAV route: `runs/2026-12-25T0827Z/O/shaav/UNIVERSE_ROUTE.md` ((s1)-(s5) done).

**Status (end of run 2026-12-25T0627Z):** reader B's Ш claim done at every universe (`runs/2026-12-25T0627Z/O/ffbsd/universe/`): `SmoothULift.lean` (`smoothOfRelativeDimension_of_lift`, general), `CurveLower.lean` (**`lowerCurve D`**: reader B's `CurveData` lowered by `lowerOver`/`mem_essImage_of_isProper`, every field reflected; `stalkEquiv`), `CurveFFLower.lean` (`stalkIsoL_specializes`, `ffEquiv`, `ffEquiv_algebraMap`), `CurveComplLower.lean` (`valuation_transport`, `hv_transport`, `placeEquivB`, `kvB`), `ShaLowerB.lean` (`toA`/`toB`: reader A's tools reused for reader B's abelian variety, `lowerAVB`, `locB`), `ShaBLower.lean` (`sigmaLow`, **`finite_sha_of_lowerB`**), `ShaBUniv.lean` (**`FFBSDShaBUniv.reading_ffbsd_sha_B_univ`**). Next: the rank claims (reader A along `lowerAV`, reader B along `lowerCurve`, `lowerAVB`, `kvB`, `gxB`), then the Tate and ShaAV readers.

**Status (end of run 2026-12-25T0427Z, final):** reader A's Ш claim done at every universe:
`runs/2026-12-25T0427Z/O/ffbsd/universe/ComplLower.lean` ((v4b): `continuous_of_valued_eq`, `kvEquivU`, `kvsEquivU`, `galvEquivU`,
`localEmbU`, `localEmbU_over`), `ShaLower.lean` ((v4c): `shaLower_injective`, `finite_sha_of_lower`), `ShaAUniv.lean`
(**`FFBSDShaAUniv.reading_ffbsd_sha_A_univ`**, compiled at the pin with the O-ffbsd-b build). Next: reader B's Ш (its
`CurveData` places and completions), reader A's rank, the Tate and ShaAV readers, with the same tools. The paragraph below
was written earlier in the run.

**Status (end of run 2026-12-25T0427Z):** (v3) done for reader A, and (v4) started (`runs/2026-12-25T0427Z/O/ffbsd/universe/`,
59 declarations, standard axioms). (v3): `PullbackULift.lean` (essential image = small schemes; `preservesLimit_cospan`: pullbacks
over an affine base are preserved, by `createsLimitOfFullyFaithfulOfIso`), `GrpULift.lean` (`grpLower` by Mathlib's
`GrpObj.ofRepresentableBy`, no product preservation needed; `ptsMulEquiv`), `PropULift.lean`, `FiniteTypeULift.lean`,
`SeparatedULift.lean` (universally closed, integral, geometrically integral, locally of finite type, closed immersion, separated,
proper: all reflect along the lift over an affine target), `AVLower.lean` (**`FFUniv.lowerAV e A`**, `overIso`, `ptsLower`).
(v4) so far: `SpecNat.lean` (`schemeSpecIso_naturality`, `specLiftIso_naturality`; **`ptsEquivLower`**: reader A's points of
`lowerAV e A` along `φ₀ : K₀ → L₀` are A's along `φ : K → L` for a compatible `L₀ ≃+* L`, as groups, natural in the algebra,
`ptsEquivLower_ptsMap`), `GalLower.lean` (`ksEquivU`, `galEquivU`, `ptsKs`, `ptsKs_galPts`: Galois-equivariant), `PlaceLower.lean`
(`placeEquivU`; (v4a) `continuous_galEquivU_symm`, Krull topologies). **Remaining for reader A's Ш at every universe:** (v4b) completions along `e`: `(placeEquivU e v).Kv ≃+* v.Kv` compatible
with `toKv` (`UniformSpace.Completion.mapRingEquiv` with continuity of `WithVal` along `e`; sized from the library: at the pin
`Valued.mem_nhds_zero`/`hasBasis_nhds_zero` are stated through `ValueGroup₀`/`restrict`, so follow Mathlib's own
`Valuation.IsEquiv.uniformContinuous_equiv` (`exists_div_eq_of_unit`, `restrict_lt_iff`), about 30 lines; no cross-ring
lemma exists), then `Kvs`, `Galv` by `ksEquivU`,
`galEquivU` at the completions, `LocalEmb` and `Over` transported; (v4c) the cocycle map `Sha A → Sha (lowerAV e A)`
(well defined and injective use only (v4a) and the global points; landing in locally trivial cocycles uses (v4b)), then
`Finite (Sha A)` from `FFBSDShaA.reading_ffbsd_sha_A` at `(lower Fq K).K0` with `Lowered.hconst`. Reader B: the same with its
`CurveData`.

**Status (end of run 2026-12-25T0227Z):** (v2) done, both halves, general and Mathlib only
(`runs/2026-12-25T0227Z/O/ffbsd/universe/`): option (a) through schemes (`FFUniv.liftFunctor`, fully faithful;
`specIso : liftLRS (Spec R) ≅ Spec (ULift R)`; `schemeLift : Scheme.{v} ⥤ Scheme.{max v w}`, fully faithful;
`schemeSpecIso`) and the essential image by lowering, not gluing (`lowerLRS`, `liftLowerIso`, `lowerScheme`,
`liftLowerSchemeIso`; `mem_essImage_of_finiteType`: a quasi-compact scheme locally of finite type over `Spec R`, `R`
small, is a lift); `BaseULift.lean` (`specLiftIso`, `mem_essImage_of_isProper`, `lowerOver`). 82 declarations, standard axioms. Next: (v3) and (v4) below, with the base: `Spec K ≅ schemeLift.obj
(Spec K₀)` from `FFUniv.lower` and `schemeSpecIso`, the structure map of `A` lowered by full faithfulness, `GrpObj` moved
along the fully faithful `schemeLift` (it preserves the finite products over the base that a group object uses: to be
proved, the next least certain piece), `IsProper`/`GeometricallyIntegral` reflected along it.

**Status (end of run 2026-12-25T0027Z):** (v1) done for reader A (`universe/FieldLower.lean`: `FFUniv.lower`,
`Lowered.hconst`); (v2) option (a) started and through locally ringed spaces (`universe/RingULift.lean`:
`CommRingCat.uliftFunctor` preserving small limits and filtered colimits; `universe/SpaceULift.lean`: `FFUniv.liftLRS`,
with `isSheaf_liftPresheaf` and `stalkIso`). Next in (v2): the lift on morphisms (a functor, fully faithful),
`liftLRS (Spec R) ≅ Spec (ULift R)` and compatibility with restriction to opens (so the lift of a scheme is a scheme),
then the essential image (finite type over `Spec K`). 23 declarations, standard axioms.

**Why it matters.** Readers A's and B's Ш claims of FunctionFieldBSD (`FFBSDShaA.reading_ffbsd_sha_A`,
`FFBSDShaB.reading_ffbsd_sha_B`) and reader A's rank claim (`FFBSDRankA.reading_ffbsd_rank_A_of_conv`, modulo two
background hypotheses) are proved for `K : Type`, because OpenAI's `Base`, `AGp` and `TheoremA` live in `Type`. The
readers state every universe `u`, so CI's coverage check says `UNIVERSE-SPECIALIZED` and counts none of them. One
general tool, "an abelian variety over a countable field in universe `u` comes from one in universe 0", would close
both Ш claims at once (COVERAGE 2/6) and is the same link the Tate and ShaAV readers lack (STATE step 4).

**Library at the pin (Mathlib d13f23b, OpenAI 25d68c071), searched this run:**
- present: `Shrink`, `Shrink.ringEquiv` (`Mathlib/Algebra/Ring/Shrink.lean`), `Countable.toSmall`;
  `TopCat.uliftFunctor`, `CommAlgCat.uliftFunctor`, `ModuleCat.uliftFunctor`, `GrpCat.uliftFunctor`;
  `Scheme.GlueData` (`AlgebraicGeometry/Gluing.lean`).
- absent: any universe lift or lowering of `Scheme`, `LocallyRingedSpace` or `CommRingCat` (`grep uliftFunctor
  Mathlib/Algebra/Category/Ring`: nothing; `AlgebraicGeometry`: only covers and `specULiftZIsTerminal`);
  OpenAI's build has none either (`ilean_decls.py … '[Uu][Ll]ift'`, `'[Uu]niverse|[Ss]hrink'`: no scheme transport).

**Pieces.**
- **(v1) the field** (small): a global function field `K : Type u` over a finite `Fq` is countable (finite over
  `RatFunc Fq`), so `K₀ := Shrink.{0} K` with `Shrink.ringEquiv`; move `Fq`, `[Algebra (RatFunc Fq) K]`,
  `FunctionField`, `hconst` along it (or take `Fq₀ := Shrink Fq`).
- **(v2) schemes** (the least certain piece; 1-2 runs): a scheme `X : Scheme.{u}` of finite type over `Spec K` is
  isomorphic to the image of a scheme over `Spec K₀` in `Scheme.{0}` under a lift functor. Two ways:
  (a) build `Scheme.uliftFunctor : Scheme.{0} ⥤ Scheme.{u}` (underlying `TopCat.uliftFunctor`, structure sheaf
  composed with a ring lift that preserves limits, stalks local), fully faithful, preserving pullbacks over a base;
  then show finite-type schemes over `Spec K` are in its essential image by a finite affine cover, each chart
  `Spec R`, `R` finitely generated over `K` hence countable, `R ≅ ULift (Shrink R)`, glued with `Scheme.GlueData`;
  (b) avoid the functor: build `X₀` by gluing the shrunk charts in `Scheme.{0}` and prove directly that `L`-points of
  `X` and `L₀`-points of `X₀` agree for every field `L : Type u` (the readers' Ш and rank use only field-valued points).
  Search Mathlib first for a ring lift functor that preserves limits and for `Scheme` gluing along a finite cover.
- **(v3) group structure and properties**: move `GrpObj`, `IsProper`, `GeometricallyIntegral` (reader A also
  `IsIntegral`, `IsLocallyNoetherian`) along the equivalence on the essential image (fully faithful functors move
  group objects: `Functor.Monoidal.ofChosenFiniteProducts`, `FullyFaithful.homMulEquiv`, as in `FFBSDTransA`).
- **(v4) points and Ш**: reader A's `PtsAdd A φ` over `L : Type u` is `PtsAdd A₀ φ₀` over `Shrink L`; then the
  Ш transport of run 2027Z (`FFBSDShaT4`) with the universe change instead of `modelKB`; reader B the same.

Order: (v1), then (v2) with option (b) first sized against (a) by a concept search, then (v3), (v4).
