import Closure.FFBSDResidueA
import Closure.FFBSDLocalA

/-!
# The two hypotheses of `FFBSDResidueA` on the model curve (O176, piece (a6), model part)

Run 2026-12-24T2227Z. For the model curve `D = curveData (modelBase t ht hconst)` of a global function field `K` and
reader A's places `placeOfX x` with completions `complK x` (runs 1427Z-1627Z):

* `completionEquiv_le_one_iff` (general): a ring isomorphism of completions along a valuation-preserving isomorphism
  preserves valuation `≤ 1` (density, the unit ball is clopen);
* **`complK_le_one_iff`**: `complK x` preserves valuation `≤ 1` (the `hv` of `FFBSDResidueA`);
* **`card_eq`**: reader A's `#k(v)` at `placeOfX x` is reader B's `q_x` (the `hq` of `FFBSDResidueA.frob_iff`);
* **`inertia_iff_model`**, **`frob_iff_model`**: reader A's local inertia and geometric Frobenius at `placeOfX x` are
  reader B's at `x`, along `FFBSDShaGen.galvE` with `complK`.
-/

namespace FFBSDResidueModelA

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD FFCurveFin FFBSDCurveA IntermediateField
open scoped WithZero

section General

variable {K L : Type} [Field K] [Field L]

/-- **`completionEquiv` preserves valuation `≤ 1`.** -/
theorem completionEquiv_le_one_iff (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰) (f : K ≃+* L)
    (hf : ∀ a, w (f a) = v a) (z : v.Completion) :
    Valued.v (completionEquiv v w f hf z) ≤ 1 ↔ Valued.v z ≤ 1 := by
  have hφ : Continuous (completionEquiv v w f hf) := by
    change Continuous (fun z => UniformSpace.Completion.mapRingHom _
      ((uniformContinuous_map v w f.toRingHom hf f.surjective).continuous) z)
    simp only [UniformSpace.Completion.mapRingHom_apply]
    exact UniformSpace.Completion.continuous_map
  have hB := Valued.isClopen_integer v.Completion
  have hB' := Valued.isClopen_integer w.Completion
  have hS : IsClosed {z : v.Completion | Valued.v (completionEquiv v w f hf z) ≤ 1 ↔ Valued.v z ≤ 1} := by
    have e : {z : v.Completion | Valued.v (completionEquiv v w f hf z) ≤ 1 ↔ Valued.v z ≤ 1} =
        ((completionEquiv v w f hf) ⁻¹' ((Valued.v : Valuation w.Completion ℤᵐ⁰).integer : Set w.Completion) ∩ ((Valued.v : Valuation v.Completion ℤᵐ⁰).integer : Set v.Completion)) ∪
          (((completionEquiv v w f hf) ⁻¹' ((Valued.v : Valuation w.Completion ℤᵐ⁰).integer : Set w.Completion))ᶜ ∩
            ((Valued.v : Valuation v.Completion ℤᵐ⁰).integer : Set v.Completion)ᶜ) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        SetLike.mem_coe, Valuation.mem_integer_iff]
      tauto
    rw [e]
    exact ((hB'.isClosed.preimage hφ).inter hB.isClosed).union
      ((hB'.isOpen.preimage hφ).isClosed_compl.inter hB.isOpen.isClosed_compl)
  refine UniformSpace.Completion.induction_on z hS fun a => ?_
  show Valued.v (completionEquiv v w f hf (a : v.Completion)) ≤ 1 ↔ Valued.v (a : v.Completion) ≤ 1
  have h1 : completionEquiv v w f hf (a : v.Completion) = ((WithVal.toVal w (f (WithVal.ofVal a)) : WithVal w) :
      w.Completion) := by
    have := completionEquiv_coe v w f hf (WithVal.ofVal a)
    simpa using this
  rw [h1, Valued.valuedCompletion_apply, Valued.valuedCompletion_apply]
  change w (f (WithVal.ofVal a)) ≤ 1 ↔ v (WithVal.ofVal a) ≤ 1
  rw [hf]

end General

variable {k : Type} [Field k] [Finite k] {K : Type} [Field K] [Algebra k K] (t : K) (ht : Transcendental k t)
  [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
  (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range)

/-- **`complK` preserves valuation `≤ 1`.** -/
theorem complK_le_one_iff (x : (curveData (modelBase t ht hconst)).Place) (z : (FFBSDLocalA.placeOfX t ht hconst x).Kv) :
    Valued.v (FFBSDLocalA.complK t ht hconst x z) ≤ 1 ↔ Valued.v z ≤ 1 := by
  rw [← completionEquiv_le_one_iff (FFBSDLocalA.placeOfX t ht hconst x).1 (vval (modelBase t ht hconst) (placesB _ x))
    (modelKB t ht hconst).symm (FFBSDLocalA.placeOfX_val t ht hconst x) z]
  rfl

/-- Reader A's valuation ring at `placeOfX x` is the valuation ring of `vval` at the closed point, along `modelK`. -/
noncomputable def vsEquiv (x : (curveData (modelBase t ht hconst)).Place) :
    (FFBSDLocalA.placeOfX t ht hconst x).1.valuationSubring ≃+*
      (vval (modelBase t ht hconst) (placesB _ x)).valuationSubring where
  toFun a := ⟨(modelKB t ht hconst).symm a.1, by
    rw [Valuation.mem_valuationSubring_iff, FFBSDLocalA.placeOfX_val]
    exact (Valuation.mem_valuationSubring_iff _ _).mp a.2⟩
  invFun b := ⟨modelKB t ht hconst b.1, by
    rw [Valuation.mem_valuationSubring_iff, ← FFBSDLocalA.placeOfX_val, RingEquiv.symm_apply_apply]
    exact (Valuation.mem_valuationSubring_iff _ _).mp b.2⟩
  left_inv a := Subtype.ext (RingEquiv.apply_symm_apply _ _)
  right_inv b := Subtype.ext (RingEquiv.symm_apply_apply _ _)
  map_mul' a b := Subtype.ext (map_mul (modelKB t ht hconst).symm a.1 b.1)
  map_add' a b := Subtype.ext (map_add (modelKB t ht hconst).symm a.1 b.1)

/-- **Reader A's `#k(v)` at `placeOfX x` is reader B's `q_x`.** -/
theorem card_eq (x : (curveData (modelBase t ht hconst)).Place) :
    (FFBSDLocalA.placeOfX t ht hconst x).card = (curveData (modelBase t ht hconst)).qv x := by
  have e2 : (placesB (modelBase t ht hconst) x).O ≃+* (vval (modelBase t ht hconst) (placesB _ x)).valuationSubring :=
    IsDiscreteValuationRing.equivValuationSubring
  exact Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv (vsEquiv t ht hconst x)).trans
    (IsLocalRing.ResidueField.mapEquiv e2).symm).toEquiv

/-- **Reader A's local inertia at `placeOfX x` is reader B's at `x`.** -/
theorem inertia_iff_model (x : (curveData (modelBase t ht hconst)).Place) (τ : (FFBSDLocalA.placeOfX t ht hconst x).Galv) :
    ReaderFFBSDA.IsInertiaLoc (FFBSDLocalA.placeOfX t ht hconst x) τ ↔
      ReaderFFBSDB.IsInertia _ x (FFBSDShaGen.galvE _ (FFBSDLocalA.placeOfX t ht hconst) (FFBSDLocalA.complK t ht hconst) x τ) :=
  FFBSDResidueA.inertia_iff _ _ _ (complK_le_one_iff t ht hconst) x τ

/-- **Reader A's local geometric Frobenius at `placeOfX x` is reader B's at `x`.** -/
theorem frob_iff_model (x : (curveData (modelBase t ht hconst)).Place) (τ : (FFBSDLocalA.placeOfX t ht hconst x).Galv) :
    ReaderFFBSDA.IsGeomFrobLoc (FFBSDLocalA.placeOfX t ht hconst x) τ ↔
      ReaderFFBSDB.IsGeomFrob _ x (FFBSDShaGen.galvE _ (FFBSDLocalA.placeOfX t ht hconst) (FFBSDLocalA.complK t ht hconst) x τ) :=
  FFBSDResidueA.frob_iff _ _ _ (complK_le_one_iff t ht hconst) x (card_eq t ht hconst x) τ

end FFBSDResidueModelA
