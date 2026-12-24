import Closure.FFCurveModel

/-!
# The function field identification of the model respects the constants (general tool)

Run 2026-12-24T1427Z, piece (v) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`): for an OpenAI
base `B`, `φ : K(B) → K` with `Spec K → B.X` over `B.k`, the identification `normFFEquiv` of the normalization's
function field with `K` sends the germ of every constant `c` to `algebraMap B.k K c` (reader A's
`SmoothCurve.compat`); for `modelBase`: `modelK_const`.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD IntermediateField

set_option backward.isDefEq.respectTransparency false in
theorem germ_top_eq_alg {Z : Scheme} [IsIntegral Z] (V : Z.Opens) [Nonempty V] (y : Γ(Z, ⊤)) :
    Z.presheaf.germ ⊤ (genericPoint Z) trivial y =
      algebraMap Γ(Z, V) Z.functionField (Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op y) := by
  rw [RingHom.algebraMap_toAlgebra, Scheme.germToFunctionField]
  erw [TopCat.Presheaf.germ_res_apply]

variable (B : Base) {K : Type} [Field K] (φ : B.X.functionField ⟶ CommRingCat.of K)
  [Algebra B.X.functionField K] (hφ : algebraMap B.X.functionField K = φ.hom)
  [Algebra.IsAlgebraic B.X.functionField K] [Algebra B.k K]

omit [Algebra B.X.functionField K] [Algebra.IsAlgebraic B.X.functionField K] [Algebra B.k K] in
set_option backward.isDefEq.respectTransparency false in
theorem secIso_appLE (U : B.X.Opens) (hne : (U : Set B.X).Nonempty) (f : Spec (CommRingCat.of K) ⟶ Sp B.k)
    (h : genMap φ ⁻¹ᵁ U ≤ f ⁻¹ᵁ ⊤) (z : Γ(Sp B.k, ⊤)) :
    (secIso φ U hne).hom (f.appLE ⊤ (genMap φ ⁻¹ᵁ U) h z) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom (f.appTop z) := by
  have key : f.appLE ⊤ (genMap φ ⁻¹ᵁ U) h ≫
      (Spec (CommRingCat.of K)).presheaf.map (eqToHom (preimage_eq_top φ U hne).symm).op = f.appTop := by
    rw [show f.appLE ⊤ (genMap φ ⁻¹ᵁ U) h =
      f.app ⊤ ≫ (Spec (CommRingCat.of K)).presheaf.map (homOfLE h).op from rfl, Category.assoc,
      ← Functor.map_comp]
    erw [show ∀ i : Opposite.op (f ⁻¹ᵁ (⊤ : (Sp B.k).Opens)) ⟶ Opposite.op ⊤,
        (Spec (CommRingCat.of K)).presheaf.map i = 𝟙 _ from
      fun i => by rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]]
    exact Category.comp_id _
  simp only [secIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  rw [← CommRingCat.comp_apply, ← Category.assoc, key, CommRingCat.comp_apply]

include hφ in
set_option backward.isDefEq.respectTransparency false in
/-- **`normFFEquiv` respects the constants.** -/
theorem normFF_const (hπ : genMap φ ≫ B.π = Sp.map (algebraMap B.k K)) (U : B.X.Opens) (hU : IsAffineOpen U)
    (hne : (U : Set B.X).Nonempty) [Nonempty ((genMap φ).fromNormalization ⁻¹ᵁ U)] (c : B.k) :
    normFFEquiv φ hφ U hU hne ((genMap φ).normalization.presheaf.germ ⊤ (genericPoint _) trivial
      ((πX B φ).appTop ((Scheme.ΓSpecIso (CommRingCat.of B.k)).inv c))) = algebraMap B.k K c := by
  rw [germ_top_eq_alg ((genMap φ).fromNormalization ⁻¹ᵁ U), normFFEquiv_algebraMap, secNorm_val]
  have hcomp : (genMap φ).toNormalization ≫ πX B φ = Sp.map (algebraMap B.k K) := by
    rw [πX, ← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hπ]
  rw [← CommRingCat.comp_apply ((πX B φ).appTop)]
  rw [show (πX B φ).appTop ≫ (genMap φ).normalization.presheaf.map
      (homOfLE (le_top : (genMap φ).fromNormalization ⁻¹ᵁ U ≤ ⊤)).op =
      (πX B φ).appLE ⊤ ((genMap φ).fromNormalization ⁻¹ᵁ U) le_top from rfl]
  rw [← CommRingCat.comp_apply ((πX B φ).appLE _ _ _),
    Scheme.Hom.appLE_comp_appLE, appLE_of_eq hcomp, secIso_appLE]
  rw [← CommRingCat.comp_apply, show Sp.map (algebraMap B.k K) =
      Spec.map (CommRingCat.ofHom (algebraMap B.k K)) from rfl, Scheme.ΓSpecIso_naturality,
    CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- **`modelK` respects the constants**: it sends the germ of the constant `c` of `modelBase` to `c ∈ K` (reader A's
`SmoothCurve.compat` for `modelBase`). -/
theorem modelK_const {k : Type} [Field k] [Finite k] {K : Type} [Field K] [Algebra k K] (t : K)
    (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
    (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range) (c : k) :
    modelK t ht hconst ((modelBase t ht hconst).X.presheaf.germ ⊤ (genericPoint _) trivial
      ((modelBase t ht hconst).π.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) = algebraMap k K c := by
  let _ := (phiT t ht).hom.toAlgebra
  have := (phiT_finite_sep t ht).1
  have := (phiT_finite_sep t ht).2
  have : Nonempty ((genMap (phiT t ht)).fromNormalization ⁻¹ᵁ U0 k) := by
    obtain ⟨y⟩ := U0_nonempty k
    obtain ⟨x, hx⟩ := from_surjective (baseP1 k) (phiT t ht) rfl y.1
    exact ⟨⟨x, show (genMap (phiT t ht)).fromNormalization x ∈ U0 k from hx ▸ y.2⟩⟩
  exact normFF_const (baseP1 k) (phiT t ht) rfl (genMap_phiT_π t ht) (U0 k) (U0_affine k) _ c

end FFCurveFin
