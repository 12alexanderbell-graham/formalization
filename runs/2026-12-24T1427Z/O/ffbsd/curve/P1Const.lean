import Closure.FFCurveP1FF
import Closure.FFCurveNormGen

/-!
# `genMap (phiT t ht)` lies over the constants (general tool)

Run 2026-12-24T1427Z, for step (iv) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`):
geometric connectedness of the normalization over `k` and reader A's `SmoothCurve.compat` both need the map
`Spec K → ℙ¹_k` of `FFCurveFin.phiT` to be a `k`-morphism.

* `gammaIso_const`: on `U0` (OpenAI's chart 0 of `ℙ¹_k`), the pullback of the constants is `MvPolynomial.C`;
* `gammaEquiv_const`, `phiT_const`: `phiT` sends the germ of a constant `c` to `algebraMap k K c`;
* **`genMap_phiT_π`**: `genMap (phiT t ht) ≫ (baseP1 k).π = Sp.map (algebraMap k K)`.
-/

namespace FFCurveFin
open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD IntermediateField Polynomial

variable (k : Type) [Field k] [Finite k]

theorem appLE_of_eq {X Y : Scheme} {f g : X ⟶ Y} (e : f = g) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) : f.appLE U V h = g.appLE U V (e ▸ h) := by subst e; rfl

/-- `Γ(ℙ¹_k, U0) ≅ Γ(Sp k, ⊤)[X]` as one iso of rings. -/
noncomputable def gammaIso : Γ((baseP1 k).X, U0 k) ≅ CommRingCat.of (MvPolynomial Unit Γ(Sp k, ⊤)) :=
  (iA k).appIso ⊤ ≪≫ (Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine Unit (Sp k)).op).symm ≪≫
    Scheme.ΓSpecIso _

set_option backward.isDefEq.respectTransparency false in
theorem gammaIso_const :
    (baseP1 k).π.appLE ⊤ (U0 k) le_top ≫ (gammaIso k).hom =
      CommRingCat.ofHom MvPolynomial.C := by
  have h1 : (baseP1 k).π.appLE ⊤ (U0 k) le_top ≫ ((iA k).appIso ⊤).hom =
      (𝔸(Unit; Sp k) ↘ Sp k).appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
    have e : iA k ≫ (baseP1 k).π = 𝔸(Unit; Sp k) ↘ Sp k := ProjectiveLine.ofAffine_π _ _
    exact appLE_of_eq e _ _ _
  rw [gammaIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h1]
  have h2 : (𝔸(Unit; Sp k) ↘ Sp k).appTop ≫
      (Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine Unit (Sp k)).op).symm.hom =
      ((AffineSpace.isoOfIsAffine Unit (Sp k)).inv ≫ 𝔸(Unit; Sp k) ↘ Sp k).appTop := rfl
  rw [← Category.assoc, h2, AffineSpace.isoOfIsAffine_inv_over, Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.isoSpec_Spec_inv, Scheme.ΓSpecIso_naturality,
    Iso.hom_inv_id, Category.id_comp]

theorem gammaEquiv_apply (x : Γ((baseP1 k).X, U0 k)) :
    gammaEquiv k x = (MvPolynomial.uniqueAlgEquiv k Unit)
      (MvPolynomial.mapEquiv Unit (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv ((gammaIso k).hom x)) :=
  rfl

theorem gammaEquiv_const (c : k) :
    gammaEquiv k ((baseP1 k).π.appLE ⊤ (U0 k) le_top ((Scheme.ΓSpecIso (.of k)).inv c)) = C c := by
  rw [gammaEquiv_apply, ← CommRingCat.comp_apply, gammaIso_const]
  have e : (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv ((Scheme.ΓSpecIso (.of k)).inv c) = c :=
    Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of k)) c
  simp only [MvPolynomial.mapEquiv_apply]
  erw [MvPolynomial.map_C]
  erw [e]
  exact (MvPolynomial.uniqueAlgEquiv k Unit).commutes c

variable {k} {K : Type} [Field K] [Algebra k K] (t : K) (ht : Transcendental k t)

theorem germ_top_eq (y : Γ(Sp k, ⊤)) :
    (baseP1 k).X.presheaf.germ ⊤ (genericPoint _) trivial ((baseP1 k).π.appTop y) =
      algebraMap Γ((baseP1 k).X, U0 k) (baseP1 k).X.functionField ((baseP1 k).π.appLE ⊤ (U0 k) le_top y) := by
  rw [show (baseP1 k).π.appLE ⊤ (U0 k) le_top =
      (baseP1 k).π.app ⊤ ≫ (baseP1 k).X.presheaf.map (homOfLE (le_top : U0 k ≤ ⊤)).op from rfl,
    RingHom.algebraMap_toAlgebra, Scheme.germToFunctionField, CommRingCat.comp_apply]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem phiT_const (c : k) :
    (phiT t ht).hom ((baseP1 k).X.presheaf.germ ⊤ (genericPoint _) trivial
      ((baseP1 k).π.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = algebraMap k K c := by
  rw [germ_top_eq]
  have := functionField_isFractionRing_of_isAffineOpen _ (U0 k) (U0_affine k)
  show (algebraMap k⟮t⟯ K) ((RatFunc.algEquivOfTranscendental t ht)
    (IsFractionRing.ringEquivOfRingEquiv (gammaEquiv k) (algebraMap _ _ _))) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, gammaEquiv_const, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C,
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

theorem top_nonempty : ((⊤ : (baseP1 k).X.Opens) : Set (baseP1 k).X).Nonempty :=
  ⟨genericPoint _, trivial⟩

set_option backward.isDefEq.respectTransparency false in
theorem secIso_top_hom (z : Γ(Spec (CommRingCat.of K), genMap (phiT t ht) ⁻¹ᵁ ⊤)) :
    (secIso (phiT t ht) ⊤ (top_nonempty (k := k))).hom z = (Scheme.ΓSpecIso (CommRingCat.of K)).hom z := by
  simp only [secIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  erw [show ∀ i : Opposite.op (⊤ : (Spec (CommRingCat.of K)).Opens) ⟶ Opposite.op ⊤,
      (Spec (CommRingCat.of K)).presheaf.map i = 𝟙 _ from
    fun i => by rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]]
  rfl

/-- **`genMap (phiT t ht)` lies over `k`**: its composite with `ℙ¹_k → Spec k` is `Spec K → Spec k`. -/
theorem genMap_phiT_π : genMap (phiT t ht) ≫ (baseP1 k).π = Sp.map (algebraMap k K) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k)).inv, ← cancel_mono (Scheme.ΓSpecIso (.of K)).hom]
  have hR : (Sp.map (algebraMap k K)).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom =
      (Scheme.ΓSpecIso (.of k)).hom ≫ CommRingCat.ofHom (algebraMap k K) := Scheme.ΓSpecIso_naturality _
  have hL : (genMap (phiT t ht)).app ⊤ ≫ (secIso (phiT t ht) ⊤ (top_nonempty (k := k))).hom =
      (baseP1 k).X.presheaf.germ ⊤ (genericPoint _) (gen_mem ⊤ (top_nonempty (k := k))) ≫ phiT t ht :=
    app_secIso _ _ _
  simp only [Category.assoc, hR, Iso.inv_hom_id_assoc]
  ext c
  have h2 := congrArg (fun f => f ((baseP1 k).π.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) (congrArg CommRingCat.Hom.hom hL)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [secIso_top_hom] at h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [← phiT_const t ht c]
  exact h2

end FFCurveFin
