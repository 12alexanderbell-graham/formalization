# Route: TateDivisorsSurface reader B from universe 0 to every universe (O176)

Run 2026-12-25T1027Z. Reader B (`runs/2026-12-23T0627Z/O/tate/B/reading.lean`) states both claims for every universe
`u`: a finite field `k : Type u`, a smooth projective surface `X : Scheme.{u}`, an algebraic closure `K : Type u`.
Its cohomology is Mathlib's `Sheaf.H.{u+1}` in `Sheaf (J X) AddCommGrpCat.{u+1}` on `Et X = ULiftHom.{u+1} X.Etale`.
The closure (`runs/2026-12-23T2227Z/O/tate/closure/TateBSurface.lean`, `closure_B_integral`, `closure_B_rational`) is
at universe 0 only, because OpenAI's frozen theorems quantify over `Type`. CI counts both claims UNIVERSE-SPECIALIZED.

Unlike the FunctionFieldBSD and ShaAV readers (Galois cohomology, so the universe link was a matter of moving schemes,
fields and groups), here the claim is about `Ext` groups in two different categories: sheaves with values in
`AddCommGrpCat.{1}` on a site with hom-sets in `Type 1` (universe 0) and sheaves with values in `AddCommGrpCat.{u+1}`
on a site with hom-sets in `Type (u+1)` (universe `u`). Mathlib at the pin has no change of universe for sheaf
cohomology. Sized from the library (annex LIV note of run 2026-12-24T1427Z), before any piece was written:

* `Functor.mapExt_bijective_of_preservesInjectiveObjects` (`DerivedCategory/Ext/MapBijective.lean`): a fully faithful
  exact functor that preserves injectives induces bijections on every `Ext`. **In Mathlib.**
* `IsGrothendieckAbelian.generatingMonomorphisms_rlp` + `injective_iff_rlp_monomorphisms_zero`: injectivity is tested
  on the subobjects of ONE separator. **In Mathlib.**
* `Sheaf.isSeparator` (`Generator/Sheaf.lean`): `∐_X freeYoneda J X (separator A)` separates `Sheaf J A`. **In Mathlib.**
* `sheafComposeNatIso` (`Sites/PreservesSheafification.lean`): `F` commutes with sheafification. **In Mathlib**; that
  `sheafCompose J F` is then exact: **not** in Mathlib.
* `Equivalence.sheafCongr`, `Equivalence.hasSheafify`, `IsDenseSubsite` and `sheafEquiv` (dense subsites). **In Mathlib.**
* `constantSheaf J D ⋙ sheafCompose J U ≅ U ⋙ constantSheaf J B` (`Sites/ConstantSheaf.lean`, for reader B's `ZZ`).
  **In Mathlib.**
* our `ExtTransport` (run 2026-12-23T1227Z): `Ext` along an equivalence of abelian categories, `Sheaf.H` along an
  equivalence of sites.

## Pieces

Write `Y₀ : Scheme.{0}` for the lowered surface (FFUniv's `lowerOver`), `Et Y₀ = ULiftHom.{1} Y₀.Etale` with
reader B's topology `J Y₀`, `EtU Y₀ = ULiftHom.{u+1} Y₀.Etale`, `eU : Et Y₀ ≌ EtU Y₀`.

* **(u1) DONE this run**, `universe/ExtInj.lean` (`Closure.UnivExtInj`, general, Mathlib only):
  `preservesInjectiveObjects_of_separator` (a fully faithful functor into a Grothendieck abelian category preserves
  injectives when a separator `F.obj G` is in its image and every subobject of it comes from `C`),
  `mapExt_bijective_of_separator`, `extEquivOfSeparator` (with `_apply`: it is `Ext.mapExactFunctor F`),
  `subobjectsFrom_id` (the hypothesis is not vacuous).
* **(u2a) DONE this run**, `universe/SheafComposeExact.lean` (`Closure.UnivSheafCompose`, general, Mathlib only):
  `preservesColimitsOfShape_sheafCompose` (`F` preserving colimits of shape `K` and sheafification ⇒ `sheafCompose J F`
  does), `preservesLimitsOfShape_sheafCompose`, the finite forms, and `preservesColimit_comp_of`.
* **(u2b) the instances on `Et Y₀` with values in `AddCommGrpCat.{u+1}`.** Probed this run
  (`universe/probe_instances.lean`, not a module): `HasSheafify (J Y₀) AddCommGrpCat.{u+1}` is NOT found by instance
  search (the plus construction needs the value category's hom universe to be the site's); it IS obtained as
  `(eU Y₀).hasSheafify (J Y₀) ((eU Y₀).inverse.inducedTopology (J Y₀)) _` (then `Abelian` is found); the plus
  construction's size hypotheses need `hasLimitsOfSizeShrink.{1,1,u+1,u+1}`, `hasColimitsOfSizeShrink`,
  `preservesLimitsOfSize_shrink` and `preservesFilteredColimitsOfSize_shrink.{1,u+1,1,u+1}` for
  `forget AddCommGrpCat.{u+1}` as named instances (each checked); with them
  `(J Y₀).PreservesSheafification AddCommGrpCat.uliftFunctor.{u+1,1}` still times out in `isDefEq` (400k heartbeats):
  next, apply the anonymous instance of `PreservesSheafification.lean` line 297 by `@` with every argument given, or
  prove it from `preservesSheafification_iff_of_adjunctions_of_hasSheafCompose` with the plus-plus adjunctions.
  Also needed: `IsGrothendieckAbelian` and `HasExt.{u+1}` of `Sheaf (J Y₀) AddCommGrpCat.{u+1}` (via
  `Sheaf.isGrothendieckAbelian_of_essentiallySmall` and `essentiallySmall_of_small_of_locallySmall`, or transported
  along `eU.sheafCongr`).
* **(u2c) the separator and its subobjects.** `F = sheafCompose (J Y₀) uliftFunctor` maps `∐_X freeYoneda X ℤ` to
  `∐_X freeYoneda X (ULift ℤ)` (coproducts by (u2a); `freeYoneda` is a sheafified coproduct of copies of the value, so
  the same argument), which is a separator by `Sheaf.isSeparator`. Subobjects: a presheaf with `Small.{0}` values is
  `P₀ ⋙ uliftFunctor` (`Shrink` with the transported structure), a subsheaf of a small-valued sheaf is small-valued,
  and the sheaf condition reflects (`Presheaf.isSheaf_of_isSheaf_comp`). Then (u1) gives
  `Sheaf.H.{1} F n ≃+ Sheaf.H.{u+1} (F.obj F) n` on `Et Y₀`.
* **(u3a) DONE this run**, `universe/SiteLift.lean` (`Closure.UnivSiteLift`, general): `sheafLiftEquiv`
  (`Sheaf J AddCommGrpCat.{max v w} ≌ Sheaf (bigTop J) AddCommGrpCat.{max v w}`, `bigTop J` the topology induced on
  `ULiftHom.{max v w} C`), `isGrothendieckAbelianLift`, `liftAll := ul J ⋙ sheafLiftEquiv.functor`, **`extEquivLiftAll`**:
  `Ext X Y n ≃+ Ext (liftAll X) (liftAll Y) n` (value universe and hom universe of the site both lifted).
* **(u3) the site.** `Sheaf (J Y₀) AddCommGrpCat.{u+1} ≌ Sheaf (JU) AddCommGrpCat.{u+1}` along `eU` (`sheafCongr`), then
  the dense subsite `EtU Y₀ ⥤ Et (lift Y₀)` (affine étale schemes over `lift Y₀` lie in the image of the lift;
  FFUniv's `schemeLift`, `mem_essImage`): `IsDenseSubsite` and `sheafEquiv`. `ExtTransport` moves `Ext` along both.
* **(u4) reader B's objects along (u2)-(u3):** `ZZ` (constant sheaves: `ConstantSheaf.lean`), `Gm`, `mu`, the Kummer
  sequence and its `extClass` (`ExtTransport.extEquiv_comp_extClass`), `pull`/`pullH` along `pullback.fst` and
  `conj σ`, `Xbar`, `Tl`, `Pic`, `cl`, `clZ`, `clQ`, `gal`.
* **(u5) the lowering of `(k, X, f, K)`** with FFUniv's tools (`lowerOver`, `smoothOfRelativeDimension_of_lift`), plus
  `IsProjectiveOver` along the lift (`PP k n` lifts to `PP (ULift k) n`), then the assembly: reader B's claims at
  every universe from `closure_B_integral`, `closure_B_rational`.

(u1)-(u3a) are general and Mathlib only (any small site); (u3b)-(u5) are reader B's.
