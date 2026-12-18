import Mathlib

/-! # O104 bridge 2 (started run 2026-12-18T1227Z): a matrix complex as a ℤ-indexed cochain complex

`chainOf r D hD` is the ℕ-chain complex `⋯ → R^{r 1} → R^{r 0}` with differentials `mulVecLin (D n)`;
`cochainOf` extends it along `ComplexShape.embeddingDownNat` (n ↦ -n) to `CochainComplex (ModuleCat R) ℤ`, the
shape of OpenAI's frozen short complexes. Terms off the image are zero (`isZero_cochainOf_pos`); the bound below
`-d` comes from `r n = 0` for `n > d`. Homology transport: `HomologicalComplex.extendHomologyIso` then
`ShortComplex.moduleCatHomologyIso` (PLAN.md, bridge 3). -/

namespace TargetO.LechCx

open CategoryTheory

universe u

variable {R : Type u} [CommRing R]

/-- The ℕ-chain complex of a matrix complex. -/
noncomputable def chainOf (r : ℕ → ℕ) (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (hD : ∀ i, D i * D (i + 1) = 0) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Fin (r n) → R))
    (fun n => ModuleCat.ofHom (Matrix.mulVecLin (D n)))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, hD n, Matrix.mulVecLin_zero]
      rfl)

/-- The same complex in OpenAI's shape: cohomological, ℤ-indexed, in degrees ≤ 0. -/
noncomputable def cochainOf (r : ℕ → ℕ) (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (hD : ∀ i, D i * D (i + 1) = 0) : CochainComplex (ModuleCat R) ℤ :=
  (chainOf r D hD).extend ComplexShape.embeddingDownNat

theorem isZero_cochainOf_pos (r : ℕ → ℕ) (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (hD : ∀ i, D i * D (i + 1) = 0) (j : ℤ) (hj : 0 < j) : Limits.IsZero ((cochainOf r D hD).X j) := by
  apply HomologicalComplex.isZero_extend_X
  intro n hn
  change -(n : ℤ) = j at hn
  omega

theorem isZero_cochainOf_low (r : ℕ → ℕ) (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (hD : ∀ i, D i * D (i + 1) = 0) (d : ℕ) (hr : ∀ i, d < i → r i = 0) (j : ℤ) (hj : j < -(d : ℤ)) :
    Limits.IsZero ((cochainOf r D hD).X j) := by
  have hn : ComplexShape.embeddingDownNat.f (Int.toNat (-j)) = j := by
    change -((Int.toNat (-j) : ℕ) : ℤ) = j; omega
  refine Limits.IsZero.of_iso ?_ (HomologicalComplex.extendXIso _ _ hn)
  have h0 : r (Int.toNat (-j)) = 0 := hr _ (by omega)
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton (Fin (r (Int.toNat (-j))) → R)
  rw [h0]; infer_instance

/-- Every term is free and finite (OpenAI's `term_free`, `term_finite`). -/
theorem free_finite (r : ℕ → ℕ) (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (hD : ∀ i, D i * D (i + 1) = 0) (j : ℤ) :
    Module.Free R ((cochainOf r D hD).X j) ∧ Module.Finite R ((cochainOf r D hD).X j) := by
  by_cases hj : 0 < j
  · have hz := isZero_cochainOf_pos r D hD j hj
    rw [ModuleCat.isZero_iff_subsingleton] at hz
    exact ⟨Module.Free.of_subsingleton _ _, inferInstance⟩
  · have hn : ComplexShape.embeddingDownNat.f (Int.toNat (-j)) = j := by
      change -((Int.toNat (-j) : ℕ) : ℤ) = j; omega
    let e := (HomologicalComplex.extendXIso (chainOf r D hD) _ hn).toLinearEquiv
    haveI : Module.Free R ((chainOf r D hD).X (Int.toNat (-j))) :=
      (inferInstance : Module.Free R (Fin (r (Int.toNat (-j))) → R))
    haveI : Module.Finite R ((chainOf r D hD).X (Int.toNat (-j))) :=
      (inferInstance : Module.Finite R (Fin (r (Int.toNat (-j))) → R))
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩

end TargetO.LechCx
