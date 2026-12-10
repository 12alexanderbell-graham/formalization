import Mathlib
universe u
namespace OAI.Geometry.SmoothPoincare
open scoped Manifold ContDiff ContinuousMap
local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)
local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(Metric.sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)
def SmoothConjectureFor (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^n) M]
    [IsManifold (𝓡 n) ∞ M], M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)
-- same thing written without notation
example : SmoothConjectureFor.{u} 4 ↔ ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ((⊤ : ℕ∞) : WithTop ℕ∞) M],
    ContinuousMap.HomotopyEquiv M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ((⊤ : ℕ∞) : WithTop ℕ∞)) := Iff.rfl
set_option pp.explicit true in
#print SmoothConjectureFor
end OAI.Geometry.SmoothPoincare
