import Mathlib
open scoped Manifold ContDiff Topology
abbrev S4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)
instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) := ⟨by simp⟩
noncomputable def negD : Diffeomorph (𝓡 4) (𝓡 4) S4 S4 ∞ :=
  { toEquiv := (Equiv.neg (EuclideanSpace ℝ (Fin 5))).subtypeEquiv (by intro x; simp)
    contMDiff_toFun := contMDiff_neg_sphere
    contMDiff_invFun := contMDiff_neg_sphere }
example : (negD ⟨EuclideanSpace.single 0 1, by simp⟩ : S4).1 0 = -1 := by
  show (-(EuclideanSpace.single 0 (1:ℝ)) : EuclideanSpace ℝ (Fin 5)) 0 = -1
  simp
