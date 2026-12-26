# Route: TateDivisorsSurface reader B from universe 0 to every universe (O176), revised

Run 2026-12-25T1227Z. Continues `runs/2026-12-25T1027Z/O/tate/UNIVERSE_ROUTE.md` (pieces (u1)-(u5); (u1), (u2),
(u3a) done there). That file planned (u3) as a dense subsite `EtU Y₀ ⥤ Et (lift Y₀)` of lifted étale schemes. Sized
from the library first (annex LIV note of run 2026-12-24T1427Z), that route needs `IsEquivalence` of the pushforward
along a functor that is NOT an equivalence of categories (an étale scheme over `lift Y₀` need not be small: a
disjoint union of a large family of copies), i.e. a one-hypercover density proof of our own. Mathlib at the pin has
the small **affine** étale site (`AlgebraicGeometry/Sites/AffineEtale.lean`: `Scheme.AffineEtale`, `topology`,
`IsOneHypercoverDense.{u} (AffineEtale.Spec S)`, `isEquivalence_of_isOneHypercoverDense` for coefficients with limits
of size `u`), and on affine étale objects the lift IS an equivalence (a ring étale over a lifted scheme is small).
So (u3) went through the affine sites:

`Sheaf (JU Y₀) A ≌ Sheaf Y₀.smallEtale A ≌ Sheaf (AE Y₀) A ≌ Sheaf (AE (lift Y₀)) A ≌ Sheaf (lift Y₀).smallEtale A
≌ Sheaf (JU (lift Y₀)) A`, `A = AddCommGrpCat.{max v w + 1}`.

## Pieces of (u3) (all `O/tate/universe/`, general, Mathlib only; local compile at the pin)

* **(u3b-i) DONE**, `EtaleULift.lean` (`Closure.UnivEtaleULift`): `etale_ulift_iff` (a ring map is étale iff its
  `ULift` is), `liftOpen`, `appLE_lift` (by `rfl`), `isOpenImmersion_lift`, `isAffineOpen_liftOpen`,
  **`etale_lift_iff`**: `Etale (schemeLift.map f) ↔ Etale f` for every morphism of schemes (reflection through
  `Etale`'s definition on all affine opens, preservation through `HasRingHomProperty.iff_exists_appLE`).
* **(u3b-ii) DONE**, `AffineEtaleULift.lean` (`Closure.UnivAffineEtaleULift`): `specIsoNat` (`schemeSpecIso` natural;
  the statement of `FFUniv.SpecNat`'s lemma, re-proved because that module imports OpenAI's library), `liftAE`,
  faithful, full, `mem_essImage_of_lft` (a quasi-compact scheme locally of finite type over a lifted scheme is a lift),
  `small_left`, essentially surjective: **`equivAE : Y₀.AffineEtale ≌ (schemeLift.obj Y₀).AffineEtale`**.
* **(u3b-iii) DONE**, `AffineEtaleSite.lean` (`Closure.UnivAffineEtaleSite`): `mem_topology_iff` (affine étale covers
  are jointly surjective on prime spectra, any scheme), **`liftAE_isDenseSubsite`**, the inverse a dense subsite
  (cocontinuity from cover preservation along the adjunction), **`sheafEquivAE`** for any coefficients.
* **(u3c)** `EtaleSheafULift.lean` (`Closure.UnivEtaleSheaf`): `affineEquiv` (Mathlib's comparison for coefficients
  with limits of size `u` only), `chain`, `liftSh = ul ⋙ chain.functor`, **`extEquivLift`**:
  `Ext F G n ≃+ Ext (liftSh F) (liftSh G) n` for abelian sheaves on reader B's site of `Y₀`. **DONE** (local compile at the
  pin, standard axioms; applies to reader B's own sheaves: `TestB.lean`).

## Remaining

* **(u4) reader B's objects along `liftSh`**: `liftSh (ZZ Y₀) ≅ ZZ (lift Y₀)` **DONE** (`ConstULift.lean`,
  `UnivConstLift.liftZZ`: each step of `chain` is a pushforward along a dense subsite whose pushforward is an
  equivalence, or its inverse, and these send constant sheaves to constant sheaves, `pushConst`/`invConst`; the value
  lift by Mathlib's `constantCommuteCompose`), `liftSh (Gm Y₀) ≅ Gm (lift Y₀)` (sections over an
  affine étale `Spec R` are `Rˣ`, so the comparison is on the affine sites, where `liftAE` is `R ↦ ULift R` and
  units of `ULift R` are `ULift` of units), `mu`, the Kummer sequence and its `extClass`
  (`ExtTransport.extEquiv_comp_extClass`), then `pull`/`pullH` along `pullback.fst` and `conj σ` (naturality of the
  chain in the scheme: base change commutes with the lift, `preservesLimit_cospan` for affine bases), `Xbar`, `Tl`,
  `Pic`, `cl`, `clZ`, `clQ`, `gal`.
* **(u5)** the lowering of `(k, X, f, K)` with FFUniv's tools (`lowerOver`, `smoothOfRelativeDimension_of_lift`), plus
  `IsProjectiveOver` along the lift, then the assembly from `closure_B_integral`, `closure_B_rational`.

## Status after run 2026-12-25T1427Z

(u4) continued (`runs/2026-12-25T1427Z/O/tate/universe/`, Mathlib only, local compile at the pin, standard axioms):
**`UnivGmLift.liftGm`**, **`liftMu`** (through the general **`chainSh`**: the chain sends a sheafified presheaf to a
sheafified presheaf, given the comparison on the lift's affine étale site, where the units presheaf is `R ↦ Rˣ` and
`liftAE` is `R ↦ ULift R`), **`UnivKummerLift.liftKummer`**, `extEquivLift_comp_extClass`, `extEquivLift_comp_mk₀`,
**`liftDelta`** (the Kummer boundary along the lift), `liftMu_trans` (the change of level). Reader B's `Gm`, `mu`,
`kummer`, `unitsPresheaf` are ours by `rfl` (`TestGm.lean`).

Open in (u4): the pullback. `liftSh ⋙ pull (schemeLift.map g) ≅ pull g ⋙ liftSh` for reader B's `pull` (left adjoint
of the restriction `push g` along `siteMap g`, base change of étale schemes), with `gmMap`, `muMap` and `constMap`
compatible, so that `pullH` (hence `picBar` along `pullback.fst` and `galLevel` along `conj σ`) moves along the lift.
Sizing before writing (annex LIV note of run 2026-12-24T1427Z): `push` is a restriction, so its compatibility with each
step of the chain is of the kind done this run (whiskering), but the affine steps need `siteMap g` on affine étale
objects (base change of `Spec R` over an affine base is affine: `isAffine_of_isAffine_isAffine_isAffine`), and `ul`
commutes with `pull` only through the mate of the `push` isomorphism (`ul` is not an equivalence: check that the mate
is an isomorphism, e.g. both sides are sheafifications of left Kan extensions and `uliftFunctor` preserves
colimits). Then `Xbar` (FFUniv's `PullbackULift` for the pullback along `Spec K → Spec k`), `Tl`, `Pic`, `cl`, `clZ`,
`clQ`, `gal`, and (u5).

## Status after run 2026-12-25T1627Z

(u4) the pullback, done for `pull` (`runs/2026-12-25T1627Z/O/tate/universe/`, Mathlib only, local compile at the pin,
57 declarations standard axioms): **`UnivPullLift.pullLiftIso`**: `liftSh Z₀ ⋙ L_L ≅ L_S ⋙ liftSh Y₀` for any left
adjoints `L_S ⊣ (siteMap g)_*`, `L_L ⊣ (siteMap (L.map g))_*`; applied to reader B's `pull`, `adj` in `TestPull.lean`
(`pullLiftB`, every universe and universe 0). How the two difficulties of the route were met:

* base change on the affine étale sites: not needed. The chain's inverse is restriction along the lift on the small
  étale site (`UnivEtLift.liftEt`, a dense subsite; `midInv`, `UnivPushLift.chainInvU`), so the push square is
  whiskering by `UnivBaseLift.siteLift` (base change commutes with the lift: `bcLift`, from
  `preservesLimit_cospan'`, the lift preserves every pullback); the chain's pull square is then an iterated mate of
  an isomorphism (`UnivPushLift.isIso_pullSq`);
* the value lift `ul`: `UnivUlPull.isIso_mate_sqU` (pullback commutes with `sheafCompose U`, general).

Open in (u4): `pullH` along the lift: `UnivPullHLift.pullH_lift` (compiled, standard axioms) reduces it to
**`kappaL g = constMap (L.map g)`** (the lift of reader B's `constMap g`, through `liftZZ` and `pullLiftB`, is the
lift's `constMap`). Sizing: both are maps `ℤ_{L Y₀} ⟶ pull (L.map g) ℤ_{L Z₀}`, determined by their adjoint
`ℤ_{L Z₀} ⟶ push (pull ℤ)` (`unit_mateEquiv_symm` for `pullSqLift`, with the push square's components, which are
identities on sections after `chainInvU`) or by the global section `1`; then `gmMap`, `muMap` along the lift (adjoint
transposes of `unitsMap`, same tools), `Xbar` (FFUniv's `PullbackULift`), `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`, and
(u5).

## Status after run 2026-12-25T1827Z

(u4) `constMap` and `pullH`, done (`runs/2026-12-25T1827Z/O/tate/universe/`, local compile at the pin, 41 declarations
standard axioms): **`UnivKappaLift.pullH_lift`**: `hE (pullH g φ n x) = pullH (L.map g) (pullLiftB.hom ≫ liftSh φ) n
(hE x)`, with **`kappaE_eq`** (the lift of `constMap g` is `constMap (L.map g)`). The identification of the constant
sheaf is now **`UnivKappaLift.ell`** (section `σ(1)` by construction), not run 1227Z's `liftZZ` (whose sections are not
visible); `hE` is `extEquivLift` followed by `ell`. General tools: `UnivKappa.cmap_lift`,
`mate_constantCommuteCompose_inv`, `sections_pushSq` (Mathlib only, `KappaGen.lean`).

Open in (u4): run 1427Z's `liftDelta` restated with `ell` (a copy of its proof); `gmMap`, `muMap` along the lift (adjoint
transposes of `unitsMap`; same method as `kappaE_eq`: a unit-mate square on sections, on the affine étale site where
`liftGm` is explicit); then `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`, and (u5).


## Status after run 2026-12-25T2027Z

(u5), the surface hypotheses and `K`, done (`runs/2026-12-25T2027Z/O/tate/universe/`, local compile at the pin, standard
axioms): **`UnivReaderLower.reader_lower`** (module of O-tatediv-b, compiled against OpenAI's library and reader B's
file): reader B's `k` finite, `SmoothOfRelativeDimension 2 f`, `IsProjectiveOver f` at universe `u` give `k₀ : Type`,
`c : k₀ ≃+* k`, `X₀`, `f₀`, `eX : lift X₀ ≅ X` with `lift f₀ = eX.hom ≫ f ≫ specLiftIso c`, and OpenAI's `Smooth f₀`,
`Projective f₀`, `krullDim X₀ ≤ 2`. Reader B's `IsProjectiveOver f₀` itself is NOT produced (it would need the square
`projLiftIso ≫ lift PPstr₀ = PPstr ≫ specLiftIso c`, a global-sections computation through `Proj.toSpecZero`); the
universe-0 closure does not need it (`TateBClose.closure_integral` takes it as an unused argument; the assembly should
call `integral_of`/`rational_of` with `Comparator.tate_divisors_surface(_integral)` directly, as `closure_integral`
does). `K`: `UnivAlgClosureLower.acK c K : k̄₀ ≃+* K` over `c`, `autE : Aut_k(K) ≃* Aut_{k₀}(k̄₀)`. General tools:
`UnivProjLift.projLiftIso` (`Proj` along the universe lift), `UnivProjProd.isClosedImmersion_h` (any `Z → R`, any
universe), `UnivProjectiveLower.liftProd`.

Open: (u4) `liftDelta` with `ell` (written as `runs/2026-12-25T2027Z/O/tate/universe/KummerEll.lean`, the same proof
for any morphism into the lifted `ℤ`; see the run record for whether it compiled), `gmMap`, `muMap`, then `Xbar`
(along `eX`, `specLiftIso c`, `acK`; FFUniv's `PullbackULift`), `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal` (along `autE`);
then the assembly: for reader B's claim at `(k, X, f, K)`, `reader_lower` and the universe-0 claim at
`(k₀, X₀, f₀, k̄₀)`, transported by (u4).

## Status after run 2026-12-25T2227Z

(u4) `gmMap`, `muMap`, done (`runs/2026-12-25T2227Z/O/tate/universe/`, local compile at the pin, 57 declarations
standard axioms). `liftGm`'s sections are not visible (it goes through the affine étale site), so reader B's `𝔾_m` is
identified across the lift by **`UnivGmEll.eGm`**, built by the general `UnivSheafifyLift.eIso` on the dense subsite
`liftEtU` (sections: `eGm_fac`); `μ_N` by `UnivGmEll.muOf eGm`, the Kummer boundary by `liftDelta_of` (any identification
of `𝔾_m`). Then **`UnivGmMapLift.gmMap_lift`**, **`muMap_lift`**, and on cohomology **`UnivPicLift.pullH_gmMap_lift`**,
**`pullH_muMap_lift`**, **`extClass_lift`** (with `hGm`, `hMu`: `hE`, then `eGm` or `muOf eGm`). Use `eGm`, `muOf eGm`
from now on, not `liftGm`, `liftMu`.

`Tl`, started after the records: `UnivTlLift.h2Equiv`, `hMu_trans`, `mem_tl_iff` compiled; the equivalence `tlEquiv` drafted (`runs/2026-12-25T2227Z/O/tate/universe/TlEquiv_draft.lean`), not compiled (memory).

Open: `Xbar` (the pullback `X ×_{Spec k} Spec K` along the lift: `L (Xbar f₀ K₀) ≅ Xbar (L f₀) (ULift K₀)`, FFUniv's
`PullbackULift`, then along `reader_lower`'s `eX`, `specLiftIso c` and `UnivAlgClosureLower.acK`: this needs reader B's
`pullH` along an ISOMORPHISM of schemes at one universe, not yet written), `Tl` (from `hMu`, `muOf_trans`), `cl` (from
`pullH_gmMap_lift`, `extClass_lift`), `clZ`, `clQ`, `gal` (from `pullH_muMap_lift` at `conj σ`, and `autE`); then the
assembly.


## Status after run 2026-12-26T0027Z

(u4)(a) `Tl`: `UnivTlLift.tlEquiv` NOT compiled (`runs/2026-12-26T0027Z/O/tate/universe/TlEquiv_draft.lean`):
the memory kill is the kernel; the membership proof of `toFun` taken from `mem_tl_iff` is one cause (fixed by
`mem_lift`), another field is a second (bisection variants in `bisect/`). (u4)(b) `cl`, `gal` along the lift for ANY morphism:
**`UnivClLift.clFam_lift`**, **`galFam_lift`** (`ClLift.lean`; reader B's `cl` and `galPi` are `clFam` at
`pullback.fst` and `galFam` at `conj σ`, by `rfl`). Last step of (u5), general: **`TateClaimTransport.integral_iff`**,
**`rational_iff`** (`ClaimTransport.lean`, Mathlib only): both claims move along any `Φ : Pic ≃+ Pic'`,
`Ψ : T ≃ₗ[R] T'`, `β : G ≃ G'` with `Ψ ∘ cl = cl' ∘ Φ` and `Ψ ∘ gal σ = gal' (β σ) ∘ Ψ`.

Open, in order:
0. `tlEquiv` (finish the bisection).
1. reader B's `pullH` functorial at every universe (`pullH (a ≫ b) = pullH a ∘ pullH b` for `gmMap` and `muMap`, and
   `pullH (𝟙 Y) = id`): run 2026-12-23T2027Z's `TateBFunctor`/`TateBConst`/`TateBInv.pullH_comp` are at universe 0 and
   import OpenAI through `TateBGmPull`; port them with `UnivGmMapLift.transpose_gmMap`. Then `pullH` along an
   isomorphism of schemes is an equivalence, compatible with `cl` and `gal`.
2. `Xbar` along the lift and along `reader_lower`'s identifications (`eX`, `specLiftIso c`, `acK`).
3. The assembly: `Φ := (pullH along eX) ∘ hGm`, `Ψ := (pullH along the Xbar isomorphism) ∘ tlEquiv`, `β` from
   `UnivAlgClosureLower.autE`; the intertwinings from `clFam_lift`, `galFam_lift` and step 1; then `integral_iff`,
   `rational_iff` applied to `TateBClose.integral_of`/`rational_of` at universe 0.

## Status after run 2026-12-26T0227Z

Compiled at the pin, standard axioms (`runs/2026-12-26T0227Z/O/tate/universe/`):
0. `Tl` along the lift: **`UnivTlLift.tlEquiv`** (`TlEquiv.lean`; built by `subEquiv` over variables: the kernel kill
   of runs 2227Z/0027Z came from the inverse laws checked at the concrete objects).
1. Reader B's pullback at EVERY universe: **`UnivTateBInv.pullH_comp`**, **`pullH_comp_mu`** (`BConst`, `BFunctor`,
   `BInv`: ports of the universe-0 modules, no OpenAI import), **`UnivTateBId.pullH_id`**, **`pullH_id_mu`** (`BId`);
   along an isomorphism `e : Y ≅ Z`: **`UnivTateBIsoH.pullHIso`**, `pullHIsoMu`, **`tlIso`** (`BIsoH`).
2. `Xbar` along the lift and `reader_lower`'s identifications: **`UnivXbarLift.xbarIso`** (`Xbar f K ≅ L (Xbar f₀ k₀̄)`),
   `xbarIso_fst`, **`xbarIso_conj`** (`conj σ` against `conj (autLow c K σ)`) (`XbarLift`).

Open, in order (the assembly):
a. `Pic` along the lift as an equivalence: `hGmEquiv` (as `UnivTlLift.hMuEquiv`, with `eGm` in place of `muOf eGm`).
b. Reader B's Kummer boundary under pullback at every universe: port run 2026-12-23T1827Z's `TateBDeltaPull`
   (`kummerMap`, `delta_pull`; reader B and `ExtSandwich` only).
c. `Φ : Pic X ≃+ Pic X₀` (`pullHIso eX` then `hGmEquiv` backwards), `Ψ : Tl (Xbar f K) ≃ₗ Tl (Xbar f₀ k₀̄)`
   (`tlIso xbarIso` then `tlEquiv` backwards), `β := autE c K`; `hcl` from `clFam_lift`, `delta_pull`, `pullH_comp`,
   `xbarIso_fst`; `hg` from `galFam_lift`, `pullH_comp_mu`, `xbarIso_conj`; then `TateClaimTransport.integral_iff`,
   `rational_iff` on `TateBClose.integral_of`/`rational_of` at universe 0 (OpenAI's theorems called directly).

## Status after run 2026-12-26T0427Z

Compiled at the pin, standard axioms (`runs/2026-12-26T0427Z/O/tate/universe/`):
b. Reader B's Kummer boundary under pullback at every universe: **`UnivTateBDeltaPull.delta_pull`** (`DeltaPull.lean`).
a, c (all but the last line). `UnivTateBAssembly` (`Assembly.lean`): `hGmEquiv`; over variable schemes `tlLiftIso`
   (`tlEquiv` then `tlIso e`), `tlLiftIso_apply`, `kummer_of_iso`, **`cl_square`**, **`gal_square`**; instantiated:
   **`phi : Pic X₀ ≃+ Pic X`**, **`psi : Tl (X₀,k₀̄) ≃ₗ[ℤ_ℓ] Tl (X_K)`**, **`psi_cl`** (`psi ∘ cl₀ = cl ∘ phi`),
   **`psi_gal`** (`psi ∘ gal₀ (autLow σ) = gal σ ∘ psi`).

Open: the transport itself (`Transport_draft.lean`: `integral_transport`, `rational_transport` over variables,
`integral_lift`, `rational_lift`; `Claims_draft.lean`: `closure_B_integral_univ`, `closure_B_rational_univ` with reader
B's exact types, from OpenAI's frozen theorems through `reader_lower`). Its kernel check is killed for memory even over
variables; `bisect/T3.lean` (reader B and `TateClaimTransport` only, one minute) isolates the cost to the identification
of reader B's `clZ` with `TateClaimTransport.clZ (ReaderTateB.cl …)` (passes with `debug.skipKernelTC`).
