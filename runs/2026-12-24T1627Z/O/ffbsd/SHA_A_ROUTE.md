# O176 FunctionFieldBSD: reader A's Ш claim through reader B's closure, sized (run 2026-12-24T1627Z)

**Why this route.** Reader A's claims quantify over a global function field `K`; OpenAI's frozen theorem and reader
B's closure (`FFBSDShaB.reading_ffbsd_sha_B`, universe 0, every `CurveData` `D`, every abelian variety over `D.K`,
every family of local embeddings `σ`) quantify over a curve. Run 1427Z built `modelBase` with `modelK : B.K ≃+* K`;
this run made every `Base` a reader-B `CurveData` with `(curveData B).K = B.K` by `rfl`
(`runs/2026-12-24T1627Z/O/ffbsd/places/CurveDataA.lean`) and matched the places. What is left is moving reader A's
objects on `K` to reader B's on `L := B.K` along `e := modelKB : L ≃+* K`, then an injection of reader A's Ш into
reader B's Ш for one family `σ`.

**Library found before sizing (concept and declaration search, per run 1427Z's note):** Mathlib at the pin:
`Over.map` of an isomorphism is an equivalence (`Over.mapIso`, instance `(Over.map f).IsEquivalence`),
`Functor.Monoidal.ofChosenFiniteProducts`, `Functor.grpObjObj`, `Functor.FullyFaithful.homMulEquiv` (group
isomorphism on `Hom` monoids), `MorphismProperty.IsStableUnderBaseChange.respectsIso` (for `GeometricallyIntegral`),
`Algebra.IsSeparable.of_equiv_equiv`, `IsSepClosure.equiv`, `IsSepClosed.lift`, `WithVal.congr`,
`UniformSpace.Completion.mapRingHom` / `extensionHom`, `HeightOneSpectrum.adicCompletion.equiv`; OpenAI:
`GeometricallyIntegral.of_smooth_connected`, `BSD.Covers` (coverage over ANY field).

**Pieces.**

1. **(t1) done this run** (`trans/TransA.lean`, 30 declarations): `avB e A` (reader A's abelian variety as reader
   B's over `L`), `ptsEquiv` (points along any `φ` with `φ ∘ e = algebraMap`), `ptsEquiv_push` (natural in the
   algebra), `push_comp`, `push_id`, `pushEquiv`, `ksEquiv : K^sep ≃ L^sep` over `e`, `galEquiv : Gal(K^sep/K) ≃*
   Gal(L^sep/L)`, **`globalEquiv : A(K^sep) ≃+ (avB e A)(L^sep)`** and **`globalEquiv_gal`** (the Galois actions
   agree). Took about 40 minutes.
2. **(t2) local fields**, one run at most: for `x : D.Place` and the reader-A place `w := placesTransport` image,
   `w.Completion ≃+* (vval x).Completion` extending `e` (`WithVal.congr` is uniform because `w ∘ e = vval x`,
   `FFCurveFin.modelPlaces_vval`; `Completion.mapRingHom` both ways; **Mathlib at the pin has uniform continuity of
   `WithVal.congr` only for two equivalent valuations on ONE ring** (`IsEquiv.uniformContinuous_congr`), so prove
   the two-ring case first: an additive map preserving the valuation is continuous at 0 by
   `Valued.hasBasis_nhds_zero`, then `uniformContinuous_addMonoidHom_of_continuous`), then `FFBSDCurveA.complA`; separable closures of
   the completions by `isSepClosure_Ks`'s argument (`Kvs ≃ Lx D x`), and `Galv ≃* Gx D x`.
3. **(t3) local points**: `PtsAdd A v.toKvs ≃+ AP (avB e A) (Lx D x)` with `ptsEquiv` (`φ := iso ∘ toKvs`), `galLoc`
   against `galAct (Gx.toAut h)` by `ptsEquiv_push`; a `LocalEmb` gives `σ x := locIso ∘ emb ∘ ksEquiv⁻¹` and
   `locPush` against `ptMap (σ x)`. Same tools as (t1): under one run.
4. **(t4) Ш map**: a cocycle `z` of reader A goes to `globalEquiv ∘ z.f ∘ galEquiv⁻¹`; reader B's `IsCocycle` needs it
   locally constant for the Krull topology, so **`galEquiv` must be continuous** (conjugation by `ksEquiv`; check
   Mathlib for a homeomorphism form of `AlgEquiv.autCongr` before proving it: the least certain piece). Local
   triviality: reader A's `LocTriv` for ALL embeddings implies reader B's for `σ` (choose one `LocalEmb` per place:
   `IsSepClosed.lift`). Coboundaries go to coboundaries both ways, so the map on quotients is injective.
5. **(t5) the claim**: `Finite` by `Finite.of_injective` from `reading_ffbsd_sha_B (curveData (modelBase …))`; then
   reader A's `reading_ffbsd_sha` at universe 0 for every `K` (`exists_sepT`, `modelBase`). Reader A's rank claim
   reuses (t2)-(t3) for the local factors (reader A's `LocalChoice`, `inertia`, `IsGeomFrobLoc`) and reader B's
   Euler-product link; its background conjunct (convergence on `Re s > 3/2`) is the same as reader B's.

Reader C: its leading and Ш claims are DEFECT (referee, `scripts/external/referee_verdicts.py ffbsd`): never closed;
its rank claim needs the same (t2)-(t3) for DVR-subring places (`FFCurveFin.vval_le_one_iff` gives the subrings).

**Status at the end of run 2026-12-24T1627Z:** (t1) done (`trans/TransA.lean`); (t2) done (`trans/ValMap.lean`:
`FFCurveFin.completionEquiv`; `trans/LocalA.lean`: `complK`, `kvsEquiv`, `galvEquiv`), about 20 minutes; (t3) done but
for `localEquiv_locPush` (`localEquiv`, `localEquiv_gal`, `sigmaOf`, `sigmaOf_ks` are proved; the statement
`localEquiv (locPush A e' P) = ptMap (sigmaOf e') (globalEquiv P)` ran out of memory at every closing step after
`refine Eq.trans ?_ key`, where `key` is `ptsEquiv_push` at `sigmaOf e'`: the goal prints to 305 KB because
`letI := FFBSDTransA.algKs …` is inlined into every type). Next: replace `algKs e` by a type synonym of `K^sep` with
an `Algebra L` instance (or make `ksEquiv` land in a structure-free form) so the terms stay small, then prove
`localEquiv_locPush` as `globalEquiv_gal` was proved; then (t4), (t5).

**Status at the end of run 2026-12-24T1827Z:** (t3) done over any reader-B curve (`runs/2026-12-24T1827Z/O/ffbsd/sha/ShaGen.lean`, `FFBSDShaGen.localE_locPush`, with `ptMap` at `SeparableClosure D.K`); over the concrete model it elaborates but the kernel runs out of memory (`drafts/LocPushA_kernelOOM.lean`). The sizing "under one run" was wrong: the whole run went to the kernel cost. (t4) drafted (`drafts/ShaGenT4.lean`: `continuous_galEquiv_symm` for the Krull topologies is proved, Mathlib had no homeomorphism form; `nonempty_localEmb`; the Ш map and its injectivity elaborate) but the kernel runs out of memory where `Ksep D` and `SeparableClosure D.K` meet; next: retype `ksEquiv`/`galEquiv`/`globalEquiv` at `Ksep D` (STATE next step 2). (t5) statement drafted (`drafts/ShaA_concrete.lean`).

**Status at the end of run 2026-12-24T2027Z:** (t4) done over any reader-B curve (`runs/2026-12-24T2027Z/O/ffbsd/sha/ShaT4.lean`, `FFBSDShaT4.shaMap_injective`, `finite_sha_of`) and (t5) done (`ShaA.lean`, `FFBSDShaA.reading_ffbsd_sha_A`, universe 0). The kernel cost of runs 1627Z-1827Z was reduction under projections against proof constants of reader B's definitions, abbreviation spellings and instance paths; remedies in the PROMPT working note of that run. The Ш route is finished; reader A's rank claim is next (STATE step 2).
