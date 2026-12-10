import Mathlib
import Readings.C0Absorb
import ComparatorChallenges.C0Absorption
import Closure.C0Absorb
import Closure.C0AbsorbAB

/-! # Target O, family O34 (bi-Lipschitz absorption of c₀): closures of readers A and B (run 2026-12-10T1028Z).
Frozen statement taken with `type_of%`. Readers A and B define c₀ as the subspace of `ℓ^∞(ℕ, ℝ)` of sequences
tending to 0; `Closure.C0AbsorbAB.isoEquiv` is an isometric linear equivalence φ of that subspace with the frozen
`C₀(ℕ, ℝ)`. Transport: F ∘ (id × φ) is an onto bi-Lipschitz map Z × c₀ → Z with the same constants (id × φ is an
isometry for the max norm); a closed subspace ≃L c₀ composed with φ is a closed subspace ≃L `C₀(ℕ, ℝ)`, excluded by
`NoLinearC0` (`TargetO.C0Absorb.no_copy`, run 2026-11-27T0628Z). -/

namespace TargetO.C0AbsorbAB

open OAI.C0Absorption Closure.C0AbsorbAB

noncomputable def φA : ReaderA.c0 ≃ₗᵢ[ℝ] ZeroAtInftyContinuousMap ℕ ℝ := isoEquiv ReaderA.c0 (fun _ => Iff.rfl)

noncomputable def φB : ReaderB.C0 ≃ₗᵢ[ℝ] ZeroAtInftyContinuousMap ℕ ℝ := isoEquiv ReaderB.c0 (fun _ => Iff.rfl)

theorem closure_A_thm_1_1 :
    (type_of% @OAI.C0Absorption.main_result) → (type_of% @ReaderA.reading_thm_1_1) := by
  rintro ⟨Z, i1, i2, hc, hs, hn, ⟨F, hF, c, C, hc0, hcC, hb⟩, -⟩
  have hiso : Isometry (Prod.map (id : Z → Z) φA) := isometry_id.prodMap φA.isometry
  refine ⟨Z, i1, i2, hc, hs, ?_, fun p => F (Prod.map id φA p), ?_, c, C, hc0, hcC, fun x x' => ?_⟩
  · rintro ⟨V, hV, ⟨e⟩⟩
    exact TargetO.C0Absorb.no_copy hn ⟨V, hV, ⟨e.trans φA.toContinuousLinearEquiv⟩⟩
  · intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := hF z
    exact ⟨(a, φA.symm b), by simp⟩
  · rw [← dist_eq_norm, ← dist_eq_norm, ← hiso.dist_eq x x']
    exact hb _ _

theorem closure_B_c0absorb :
    (type_of% @OAI.C0Absorption.main_result) → (type_of% @ReaderB.reading_c0absorb) := by
  rintro ⟨Z, i1, i2, hc, hs, hn, ⟨F, hF, c, C, hc0, hcC, hb⟩, -⟩
  have hiso : Isometry (Prod.map (id : Z → Z) φB) := isometry_id.prodMap φB.isometry
  refine ⟨Z, i1, i2, hc, hs, ?_, fun p => F (Prod.map id φB p), ?_, c, C, hc0, hcC, fun x x' => ?_⟩
  · intro S hS
    exact ⟨fun e => TargetO.C0Absorb.no_copy hn ⟨S, hS, ⟨e.trans φB.toContinuousLinearEquiv⟩⟩⟩
  · intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := hF z
    exact ⟨(a, φB.symm b), by simp⟩
  · rw [← hiso.dist_eq x x']
    exact hb _ _

end TargetO.C0AbsorbAB

#print axioms TargetO.C0AbsorbAB.closure_A_thm_1_1
#print axioms TargetO.C0AbsorbAB.closure_B_c0absorb
