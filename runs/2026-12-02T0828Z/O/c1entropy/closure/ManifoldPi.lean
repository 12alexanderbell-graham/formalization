import Mathlib

/-! # Finite products of `C^n` manifolds are `C^n` manifolds (run 2026-12-02T0828Z, target O, family O97)

Mathlib has the charted space of a finite product (`piChartedSpace`, model `ModelPi H`) and its model with corners
(`ModelWithCorners.pi`), but no `IsManifold` instance for it: all three blind readers of O97 (a `C^1` self-map of
`S¹ × (S²)^{q+1}`) found the gap and had to assume the smooth structure (reader A as a conjunct, reader B as a
separate `sorry`, reader C existentially). This module fills it, as Mathlib does for binary products
(`contDiffGroupoid_prod`, `IsManifold.prod`): the transition maps of a product atlas are products of transition
maps, and a product of `C^n` maps on a product of sets is `C^n` (`contDiffOn_pi`). General: any finite family. -/

open Set
open scoped Manifold ContDiff

namespace TargetO.ManifoldPi

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)] (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  {n : WithTop ℕ∞}

/-- The `C^n` pregroupoid property is stable under finite products. -/
theorem contDiffOn_pi_model (f : ∀ i, H i → H i) (s : ∀ i, Set (H i))
    (h : ∀ i, ContDiffOn 𝕜 n (I i ∘ f i ∘ (I i).symm) ((I i).symm ⁻¹' s i ∩ range (I i))) :
    ContDiffOn 𝕜 n (ModelWithCorners.pi I ∘ (fun x i => f i (x i)) ∘ (ModelWithCorners.pi I).symm)
      ((ModelWithCorners.pi I).symm ⁻¹' (Set.pi univ s) ∩ range (ModelWithCorners.pi I)) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hc : ContDiff 𝕜 n (fun x : ∀ j, E j => x i) :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := E) i).contDiff
  refine ((h i).comp hc.contDiffOn ?_)
  rintro x ⟨hx1, ⟨y, rfl⟩⟩
  exact ⟨hx1 i trivial, ⟨y i, rfl⟩⟩

/-- A finite product of `C^n` open partial homeomorphisms is `C^n`. -/
theorem contDiffGroupoid_pi {e : ∀ i, OpenPartialHomeomorph (H i) (H i)}
    (he : ∀ i, e i ∈ contDiffGroupoid n (I i)) :
    OpenPartialHomeomorph.pi e ∈ contDiffGroupoid n (ModelWithCorners.pi I) :=
  ⟨contDiffOn_pi_model I (fun i => e i) (fun i => (e i).source) fun i => (he i).1,
    contDiffOn_pi_model I (fun i => (e i).symm) (fun i => (e i).target) fun i => (he i).2⟩

theorem pi_symm_trans {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    (f g : ∀ i, OpenPartialHomeomorph (M i) (H i)) :
    (OpenPartialHomeomorph.pi f).symm.trans (OpenPartialHomeomorph.pi g) =
      OpenPartialHomeomorph.pi fun i => (f i).symm.trans (g i) := by
  apply OpenPartialHomeomorph.toPartialEquiv_injective
  change (PartialEquiv.pi fun i => (f i).toPartialEquiv).symm.trans
      (PartialEquiv.pi fun i => (g i).toPartialEquiv) =
    PartialEquiv.pi fun i => (f i).toPartialEquiv.symm.trans (g i).toPartialEquiv
  rw [PartialEquiv.pi_symm, PartialEquiv.pi_trans]

/-- **A finite product of `C^n` manifolds is a `C^n` manifold** (model `ModelWithCorners.pi I`). -/
instance isManifold_pi (M : ι → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
    [∀ i, IsManifold (I i) n (M i)] : IsManifold (ModelWithCorners.pi I) n (∀ i, M i) where
  compatible := by
    rintro f g ⟨f', hf, rfl⟩ ⟨g', hg, rfl⟩
    rw [pi_symm_trans]
    exact contDiffGroupoid_pi I fun i =>
      (contDiffGroupoid n (I i)).compatible (hf i trivial) (hg i trivial)

/-- A finite product of boundaryless models is boundaryless. -/
instance boundaryless_pi [∀ i, (I i).Boundaryless] : (ModelWithCorners.pi I).Boundaryless where
  range_eq_univ := by
    change range (Pi.map fun i => (I i : H i → E i)) = univ
    rw [Set.range_piMap]
    simp [ModelWithCorners.Boundaryless.range_eq_univ]

/-- Non-vacuity: `(S²)³` is a smooth manifold with this instance. -/
example : IsManifold (ModelWithCorners.pi fun _ : Fin 3 => 𝓡 2) ∞
    (Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact isManifold_pi (fun _ : Fin 3 => 𝓡 2) (fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Non-vacuity of the boundaryless instance. -/
example : (ModelWithCorners.pi fun _ : Fin 3 => 𝓡 2).Boundaryless := inferInstance

end TargetO.ManifoldPi
