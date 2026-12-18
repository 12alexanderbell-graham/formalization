import Mathlib
import Readings.Ramsey
import Closure.RamseyClassAB

/-! # Target O, family O21: reader B's Classification reading implies reader C's (run 2026-12-18T1027Z)

Reader C writes the coordinate field as a `Subfield ℝ` (`Subfield.closure` of the coordinates), the points with
`Fin.cases`, and the multiplication map as `TensorProduct.lift id id`; B as an `IntermediateField ℚ ℝ`
(`IntermediateField.adjoin`), `Fin.cons` and `lmul'`. The two fields have the same carrier (the prime field lies in
every subfield), so they are isomorphic as ℚ-algebras (`fieldEquiv`); the criterion is transported along any
ℚ-algebra isomorphism that matches the points and the multiplication maps (`gcrit_map`, general tool), in both
directions. `ClassCFrozen.lean` composes this with `B_classification`. -/

namespace TargetO.RamseyClassC

open scoped TensorProduct
open TargetO.RamseyClassAB (E)

/-- The tensor criterion over any ℚ-algebra field `F`, points `p` and multiplication map `m`. -/
def GCrit {s d : ℕ} {F : Type*} [Field F] [Algebra ℚ F] (p : Fin s → Fin (d + 1) → F)
    (m : F ⊗[ℚ] F →ₐ[ℚ] F) : Prop :=
  ∃ P : Matrix (Fin (d + 1)) (Fin (d + 1)) (F ⊗[ℚ] F),
    (∀ i : Fin s, ∑ α : Fin (d + 1), ∑ β : Fin (d + 1),
        (p i α ⊗ₜ[ℚ] (1 : F)) * P α β * ((1 : F) ⊗ₜ[ℚ] p i β) = 0) ∧
    ∀ α β : Fin d, m (P α.succ β.succ) = if α = β then 1 else 0

/-- general tool: the criterion is transported along a ℚ-algebra isomorphism matching points and products. -/
theorem gcrit_map {s d : ℕ} {F₁ F₂ : Type*} [Field F₁] [Algebra ℚ F₁] [Field F₂] [Algebra ℚ F₂]
    (e : F₁ ≃ₐ[ℚ] F₂) {p₁ : Fin s → Fin (d + 1) → F₁} {p₂ : Fin s → Fin (d + 1) → F₂}
    {m₁ : F₁ ⊗[ℚ] F₁ →ₐ[ℚ] F₁} {m₂ : F₂ ⊗[ℚ] F₂ →ₐ[ℚ] F₂}
    (hp : ∀ i k, e (p₁ i k) = p₂ i k)
    (hm : ∀ z, m₂ (Algebra.TensorProduct.map (e : F₁ →ₐ[ℚ] F₂) (e : F₁ →ₐ[ℚ] F₂) z) = e (m₁ z)) :
    GCrit p₁ m₁ → GCrit p₂ m₂ := by
  rintro ⟨P, h1, h2⟩
  let T := Algebra.TensorProduct.map (e : F₁ →ₐ[ℚ] F₂) (e : F₁ →ₐ[ℚ] F₂)
  refine ⟨fun α β => T (P α β), fun i => ?_, fun α β => ?_⟩
  · have := congrArg T (h1 i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [map_mul, map_mul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    simp only [AlgEquiv.coe_algHom, map_one, hp]
  · rw [hm, h2 α β]
    split_ifs <;> simp

/-- The two coordinate fields have the same elements. -/
theorem mem_iff {s d : ℕ} (a : Fin s → E d) (x : ℝ) :
    x ∈ ReaderC.coordField a ↔ x ∈ ReaderB.coordField a := by
  have h : (ReaderB.coordField a).toSubfield = ReaderC.coordField a := by
    unfold ReaderB.coordField ReaderC.coordField
    rw [IntermediateField.adjoin_toSubfield]
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro y (⟨q, rfl⟩ | hy)
      · simpa using SubfieldClass.ratCast_mem (Subfield.closure _) q
      · exact Subfield.subset_closure hy
    · exact Subfield.closure_mono Set.subset_union_right
  rw [← h]; rfl

/-- The ℚ-algebra isomorphism between C's and B's coordinate fields (identity on elements). -/
noncomputable def fieldEquiv {s d : ℕ} (a : Fin s → E d) :
    ReaderC.coordField a ≃ₐ[ℚ] ReaderB.coordField a where
  toFun x := ⟨x.1, (mem_iff a x.1).mp x.2⟩
  invFun x := ⟨x.1, (mem_iff a x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' q := by
    apply Subtype.ext
    simp only [IntermediateField.coe_algebraMap_apply]
    rw [eq_ratCast (algebraMap ℚ ℝ) q]
    show ((algebraMap ℚ (ReaderC.coordField a) q : ReaderC.coordField a) : ℝ) = _
    rw [eq_ratCast (algebraMap ℚ (ReaderC.coordField a)) q]
    simp

theorem fieldEquiv_val {s d : ℕ} (a : Fin s → E d) (x : ReaderC.coordField a) :
    ((fieldEquiv a x : ReaderB.coordField a) : ℝ) = x := rfl

theorem fieldEquiv_symm_val {s d : ℕ} (a : Fin s → E d) (x : ReaderB.coordField a) :
    (((fieldEquiv a).symm x : ReaderC.coordField a) : ℝ) = x := rfl

theorem C_to_B {s d : ℕ} (a : Fin s → E d) : ReaderC.ClassificationWitness a → ReaderB.HasTensorMatrix a := by
  intro h
  refine gcrit_map (p₁ := ReaderC.coordPt a) (m₁ := ReaderC.mF a) (fieldEquiv a) (fun i k => ?_)
    (fun z => ?_) h
  · refine Fin.cases ?_ (fun j => ?_) k
    · apply Subtype.ext; simp [ReaderC.coordPt, ReaderB.pvec, fieldEquiv_val]
    · apply Subtype.ext; simp [ReaderC.coordPt, ReaderB.pvec, fieldEquiv_val]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [Algebra.TensorProduct.map_tmul, ReaderB.mF, Algebra.TensorProduct.lmul'_apply_tmul,
        ReaderC.mF, Algebra.TensorProduct.lift_tmul, AlgEquiv.coe_algHom, AlgHom.id_apply, map_mul]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem B_to_C {s d : ℕ} (a : Fin s → E d) : ReaderB.HasTensorMatrix a → ReaderC.ClassificationWitness a := by
  intro h
  refine gcrit_map (p₁ := ReaderB.pvec a) (m₁ := ReaderB.mF a) (p₂ := ReaderC.coordPt a)
    (m₂ := ReaderC.mF a) (fieldEquiv a).symm (fun i k => ?_) (fun z => ?_) h
  · refine Fin.cases ?_ (fun j => ?_) k
    · apply Subtype.ext; simp [ReaderC.coordPt, ReaderB.pvec, fieldEquiv_symm_val]
    · apply Subtype.ext; simp [ReaderC.coordPt, ReaderB.pvec, fieldEquiv_symm_val]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [Algebra.TensorProduct.map_tmul, ReaderB.mF, Algebra.TensorProduct.lmul'_apply_tmul,
        ReaderC.mF, Algebra.TensorProduct.lift_tmul, AlgEquiv.coe_algHom, AlgHom.id_apply, map_mul]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Reader B's Classification reading implies reader C's. -/
theorem C_of_B : (type_of% @ReaderB.readingClassification) → (type_of% @ReaderC.readingC_classification) := by
  intro hB s d a hinj hs hspan
  refine Iff.trans (hB a hinj hs hspan) ⟨B_to_C a, C_to_B a⟩

end TargetO.RamseyClassC

#print axioms TargetO.RamseyClassC.C_of_B
