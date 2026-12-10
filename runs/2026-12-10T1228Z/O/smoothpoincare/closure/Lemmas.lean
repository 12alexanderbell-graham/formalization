import Mathlib

/-!
# Closure helpers (target O, smooth Poincaré): transporting a smooth atlas along a homeomorphism

Given a charted space `X` and a homeomorphism `e : X ≃ₜ Y`, `Transport.charts e` is the atlas on
`Y` whose charts are `e.symm.transOpenPartialHomeomorph f` for the charts `f` of `X`
(the construction of OpenAI's `liftDiffeomorph`, OAI/Geometry/SmoothPoincare.lean, for a general
homeomorphism rather than `Homeomorph.ulift`). It is `C^n` when `X` is, and `e` is then a `C^n`
diffeomorphism `X ≃ₘ Y`: in these charts both directions have the identity coordinate expression.
-/

open scoped Manifold ContDiff Topology

namespace TargetO.SmoothPoincare.Transport

universe u v w wE

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type wE} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type w} [TopologicalSpace H]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type v} [TopologicalSpace Y]

/-- The atlas of `X` moved to `Y` along `e`. -/
@[instance_reducible] noncomputable def charts (e : X ≃ₜ Y) : ChartedSpace H Y where
  atlas := (fun f => e.symm.transOpenPartialHomeomorph f) '' atlas H X
  chartAt y := e.symm.transOpenPartialHomeomorph (chartAt H (e.symm y))
  mem_chart_source y := mem_chart_source H (e.symm y)
  chart_mem_atlas y := ⟨_, chart_mem_atlas H (e.symm y), rfl⟩

omit [ChartedSpace H X] in
/-- Coordinate changes of the transported atlas agree with those of the original one. -/
theorem symm_trans_eqOnSource (e : X ≃ₜ Y) (f g : OpenPartialHomeomorph X H) :
    (e.symm.transOpenPartialHomeomorph f).symm.trans (e.symm.transOpenPartialHomeomorph g) ≈
      f.symm.trans g := by
  refine ⟨?_, ?_⟩
  · ext z
    simp [Homeomorph.transOpenPartialHomeomorph_eq_trans]
  · intro z _
    simp [Homeomorph.transOpenPartialHomeomorph_eq_trans]

theorem isManifold (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n X] (e : X ≃ₜ Y) :
    letI := charts (H := H) e
    IsManifold I n Y := by
  let _ := charts (H := H) e
  exact
    { compatible := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact (contDiffGroupoid n I).mem_of_eqOnSource
          ((contDiffGroupoid n I).compatible hf hg) (symm_trans_eqOnSource e f g) }

/-- `e` is a `C^n` diffeomorphism from `X` onto `Y` with the transported atlas. -/
noncomputable def diffeo (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n X]
    (e : X ≃ₜ Y) :
    letI := charts (H := H) e
    Diffeomorph I I X Y n :=
  letI := charts (H := H) e
  { toEquiv := e.toEquiv
    contMDiff_toFun := fun x => by
      refine contMDiffAt_iff.mpr ⟨e.continuous.continuousAt, ?_⟩
      have h := (contMDiffAt_iff.mp (contMDiffAt_id (I := I) (n := n) (x := x))).2
      have key : (extChartAt I (e x) : Y → E) ∘ e ∘ (extChartAt I x).symm =
          (extChartAt I x : X → E) ∘ id ∘ (extChartAt I x).symm := by
        funext z
        show I (chartAt H (e.symm (e x)) (e.symm (e ((extChartAt I x).symm z)))) =
          I (chartAt H x ((extChartAt I x).symm z))
        simp only [Homeomorph.symm_apply_apply]
      change ContDiffWithinAt 𝕜 n
        ((extChartAt I (e x) : Y → E) ∘ e ∘ (extChartAt I x).symm) (Set.range I)
        (extChartAt I x x)
      rw [key]
      exact h
    contMDiff_invFun := fun y => by
      refine contMDiffAt_iff.mpr ⟨e.symm.continuous.continuousAt, ?_⟩
      have h := (contMDiffAt_iff.mp (contMDiffAt_id (I := I) (n := n) (x := e.symm y))).2
      have key : (extChartAt I (e.symm y) : X → E) ∘ e.symm ∘ (extChartAt I y).symm =
          (extChartAt I (e.symm y) : X → E) ∘ id ∘ (extChartAt I (e.symm y)).symm := by
        funext z
        show I (chartAt H (e.symm y) (e.symm (e ((chartAt H (e.symm y)).symm (I.symm z))))) =
          I (chartAt H (e.symm y) ((chartAt H (e.symm y)).symm (I.symm z)))
        simp only [Homeomorph.symm_apply_apply]
      change ContDiffWithinAt 𝕜 n
        ((extChartAt I (e.symm y) : X → E) ∘ e.symm ∘ (extChartAt I y).symm) (Set.range I)
        (extChartAt I y y)
      rw [key]
      exact h }

/-- If `X` is not diffeomorphic to `Z`, neither is `Y` with the atlas transported from `X`. -/
theorem isEmpty_diffeo (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n X]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] (e : X ≃ₜ Y)
    (hd : ¬ Nonempty (Diffeomorph I I X Z n)) :
    letI := charts (H := H) e
    IsEmpty (Diffeomorph I I Y Z n) := by
  let _ := charts (H := H) e
  exact ⟨fun d => hd ⟨(diffeo I n e).trans d⟩⟩

theorem not_nonempty_diffeo (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) [IsManifold I n X]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] (e : X ≃ₜ Y)
    (hd : ¬ Nonempty (Diffeomorph I I X Z n)) :
    letI := charts (H := H) e
    ¬ Nonempty (Diffeomorph I I Y Z n) := by
  let _ := charts (H := H) e
  exact fun ⟨d⟩ => hd ⟨(diffeo I n e).trans d⟩

end TargetO.SmoothPoincare.Transport
