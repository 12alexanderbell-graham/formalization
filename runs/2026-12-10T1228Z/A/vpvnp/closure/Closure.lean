import Mathlib
import Challenge
import Readings.VPA
import Readings.VPB
import Readings.VPC
import Closure.VPLemmas

/-!
# Closure of the VP ≠ VNP readings (target A, run 2026-12-10T1228Z)

Each reading of the three blind readers is derived from Anthropic's frozen statements
(`Solution.mainTheorem`, `Solution.mainTheoremApprox`, `Solution.separation`, `Solution.separationClosure`).
Reader C's Corollary 1.2 is false as written (its `VP ⊆ VNP` half fails: reader C's VNP bounds the variable
*indices* of `f n` by a polynomial, its VP only their *number*); its negation is proved, and the other half
(`∃ F ∈ VNP, F ∉ VP`) is derived from the frozen separation.

Facts used: the frozen `perm` (`∏ X (σ i, i)`) equals the readers' `PERM` (`∏ X (i, σ i)`) literally (reindex by
`σ⁻¹`); the frozen `hc` and the readers' `HC` coincide (reader C's `∀ x y, SameCycle` is `IsCycleOn univ`).
-/

open MvPolynomial Statement

namespace TargetA.VPVNP

/-! ## Theorem 1.1 -/

theorem A_reading_thm_1_1.{u} (H : type_of% @Solution.mainTheorem.{u}) :
    type_of% @ReaderVPA.reading_thm_1_1.{u} := by
  obtain ⟨c, hc, h⟩ := H
  refine ⟨c, hc, fun p _ => ?_⟩
  obtain ⟨m₀, hm⟩ := h p
  refine ⟨m₀, ?_⟩
  intro k _ _ m hm₀ s hs
  rcases hs with h1 | ⟨hp, h2⟩
  · exact (hm k m hm₀ s).1 (by rw [hc_eq]; exact computes_of_A h1)
  · exact (hm k m hm₀ s).2 hp (by rw [perm_eq]; exact computes_of_A h2)

theorem B_reading_thm_1_1.{u, v} (H₁ : type_of% @Solution.mainTheorem.{u})
    (H₂ : type_of% @Solution.mainTheorem.{v}) : type_of% @ReaderVPB.reading_thm_1_1.{u, v} := by
  obtain ⟨c₁, hc₁, h₁⟩ := H₁
  obtain ⟨c₂, hc₂, h₂⟩ := H₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun p _ => ?_⟩
  obtain ⟨m₁, hm₁⟩ := h₁ p
  obtain ⟨m₂, hm₂⟩ := h₂ p
  refine ⟨max (max m₁ m₂) 1, ?_, ?_⟩
  · intro k _ hk m hm
    have := hk
    have hm' : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have h1m : 1 ≤ m := le_trans (le_max_right _ _) hm
    refine ⟨fun L hL => ?_, fun hp L hL => ?_⟩
    · exact beyond_anti (min_le_left _ _) h1m
        ((hm₁ k m hm' L.length).1 (by rw [hc_eq]; exact computes_of_B hL))
    · exact beyond_anti (min_le_left _ _) h1m
        ((hm₁ k m hm' L.length).2 hp (by rw [perm_eq]; exact computes_of_B hL))
  · intro k _ hk m hm
    have := hk
    have hm' : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have h1m : 1 ≤ m := le_trans (le_max_right _ _) hm
    refine ⟨fun L hL => ?_, fun hp L hL => ?_⟩
    · exact beyond_anti (min_le_right _ _) h1m
        ((hm₂ k m hm' L.length).1 (by rw [hc_eq]; exact computes_of_B hL))
    · exact beyond_anti (min_le_right _ _) h1m
        ((hm₂ k m hm' L.length).2 hp (by rw [perm_eq]; exact computes_of_B hL))

theorem C_reading_thm_1_1.{u} (H : type_of% @Solution.mainTheorem.{u}) :
    type_of% @ReaderVPC.reading_thm_1_1.{u} := by
  obtain ⟨c, hc, h⟩ := H
  refine ⟨c, hc, fun p _ => ?_⟩
  obtain ⟨m₀, hm⟩ := h p
  refine ⟨m₀, ?_⟩
  intro k _ hk m hm₀
  have := hk
  refine ⟨fun gs hgs => ?_, fun hp gs hgs => ?_⟩
  · exact (hm k m hm₀ gs.length).1 (by rw [hc_eq_C]; exact computes_of_C hgs)
  · exact (hm k m hm₀ gs.length).2 hp (by rw [perm_eq]; exact computes_of_C hgs)

/-! ## Corollary 1.2 -/

theorem A_reading_cor_1_2.{u} (H : type_of% @Solution.separation.{u}) :
    type_of% @ReaderVPA.reading_cor_1_2.{u} := by
  intro k _
  refine (Set.ssubset_iff_of_subset (A_vp_sub_vnp k)).2 ?_
  obtain ⟨f, hf, hnf⟩ := Set.exists_of_ssubset (H k)
  exact ⟨tr f, A_vnp_of_frozen hf, fun h => hnf (A_vp_tr hf h)⟩

theorem B_reading_cor_1_2.{u} (H : type_of% @Solution.separation.{u}) :
    type_of% @ReaderVPB.reading_cor_1_2.{u} := by
  intro k _
  refine (Set.ssubset_iff_of_subset (B_vp_sub_vnp k)).2 ?_
  obtain ⟨f, hf, hnf⟩ := Set.exists_of_ssubset (H k)
  exact ⟨tr f, B_vnp_of_frozen hf, fun h => hnf (B_vp_tr hf h)⟩

/-- Reader C's Corollary 1.2 is false as written: its first half `∀ F, InVP F → InVNP F` fails over every
field (`F n = X_{(n+1)^n}`), so the conjunction fails for `ULift ℚ`. -/
theorem C_reading_cor_1_2_false.{u} : ¬ type_of% @ReaderVPC.reading_cor_1_2.{u} := by
  intro h
  exact C_vp_not_sub_vnp (ULift.{u} ℚ) (h (ULift.{u} ℚ)).1

/-- The second half of reader C's Corollary 1.2 (`∃ F ∈ VNP, F ∉ VP`), from the frozen separation. -/
theorem C_reading_cor_1_2_strict.{u} (H : type_of% @Solution.separation.{u}) :
    ∀ (k : Type u) [Field k], ∃ F : ℕ → MvPolynomial ℕ k, ReaderVPC.InVNP F ∧ ¬ ReaderVPC.InVP F := by
  intro k _
  obtain ⟨f, hf, hnf⟩ := Set.exists_of_ssubset (H k)
  exact ⟨tr f, C_vnp_of_frozen hf, fun h => hnf (C_vp_tr hf h)⟩

/-! ## Theorem 1.4 -/

theorem A_reading_thm_1_4.{u} (H₁ : type_of% @Solution.mainTheoremApprox.{u})
    (H₂ : type_of% @Solution.separationClosure.{u}) : type_of% @ReaderVPA.reading_thm_1_4.{u} := by
  refine ⟨?_, fun k _ hsub => ?_⟩
  · obtain ⟨c, hc, h⟩ := H₁
    refine ⟨c, hc, fun p _ => ?_⟩
    obtain ⟨m₀, hm⟩ := h p
    refine ⟨m₀, ?_⟩
    intro k _ _ m hm₀ s g hg hap
    rcases hap with h1 | ⟨hp, h2⟩
    · exact (hm k m hm₀ s).1 (by rw [hc_eq]; exact approx_of_A hg h1)
    · exact (hm k m hm₀ s).2 hp (by rw [perm_eq]; exact approx_of_A hg h2)
  · obtain ⟨f, hf, hnf⟩ := Set.not_subset.1 (H₂ k)
    exact hnf (A_vpbar_tr hf (hsub (A_vnp_of_frozen hf)))

theorem B_reading_thm_1_4.{u, v} (H₁ : type_of% @Solution.mainTheoremApprox.{u})
    (H₂ : type_of% @Solution.mainTheoremApprox.{v}) (H₃ : type_of% @Solution.separationClosure.{u}) :
    type_of% @ReaderVPB.reading_thm_1_4.{u, v} := by
  refine ⟨?_, fun k _ hsub => ?_⟩
  · obtain ⟨c₁, hc₁, h₁⟩ := H₁
    obtain ⟨c₂, hc₂, h₂⟩ := H₂
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun p _ => ?_⟩
    obtain ⟨m₁, hm₁⟩ := h₁ p
    obtain ⟨m₂, hm₂⟩ := h₂ p
    refine ⟨max (max m₁ m₂) 1, ?_, ?_⟩
    · intro k _ hk m hm
      have := hk
      have hm' : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      have h1m : 1 ≤ m := le_trans (le_max_right _ _) hm
      refine ⟨fun L hL => ?_, fun hp L hL => ?_⟩
      · exact beyond_anti (min_le_left _ _) h1m
          ((hm₁ k m hm' L.length).1 (by rw [hc_eq]; exact approx_of_B hL))
      · exact beyond_anti (min_le_left _ _) h1m
          ((hm₁ k m hm' L.length).2 hp (by rw [perm_eq]; exact approx_of_B hL))
    · intro k _ hk m hm
      have := hk
      have hm' : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      have h1m : 1 ≤ m := le_trans (le_max_right _ _) hm
      refine ⟨fun L hL => ?_, fun hp L hL => ?_⟩
      · exact beyond_anti (min_le_right _ _) h1m
          ((hm₂ k m hm' L.length).1 (by rw [hc_eq]; exact approx_of_B hL))
      · exact beyond_anti (min_le_right _ _) h1m
          ((hm₂ k m hm' L.length).2 hp (by rw [perm_eq]; exact approx_of_B hL))
  · obtain ⟨f, hf, hnf⟩ := Set.not_subset.1 (H₃ k)
    exact hnf (B_vpbar_tr hf (hsub (B_vnp_of_frozen hf)))

theorem C_reading_thm_1_4.{u} (H : type_of% @Solution.mainTheoremApprox.{u}) :
    type_of% @ReaderVPC.reading_thm_1_4.{u} := by
  obtain ⟨c, hc, h⟩ := H
  refine ⟨c, hc, fun p _ => ?_⟩
  obtain ⟨m₀, hm⟩ := h p
  refine ⟨m₀, ?_⟩
  intro k _ hk m hm₀
  have := hk
  refine ⟨fun gs hgs => ?_, fun hp gs hgs => ?_⟩
  · exact (hm k m hm₀ gs.length).1 (by rw [hc_eq_C]; exact approx_of_C hgs)
  · exact (hm k m hm₀ gs.length).2 hp (by rw [perm_eq]; exact approx_of_C hgs)

theorem C_reading_thm_1_4'.{u} (H : type_of% @Solution.separationClosure.{u}) :
    type_of% @ReaderVPC.reading_thm_1_4'.{u} := by
  intro k _ h
  obtain ⟨f, hf, hnf⟩ := Set.not_subset.1 (H k)
  exact hnf (C_vpbar_tr hf (h _ (C_vnp_of_frozen hf)))

end TargetA.VPVNP

#print axioms TargetA.VPVNP.A_reading_thm_1_1
#print axioms TargetA.VPVNP.B_reading_thm_1_1
#print axioms TargetA.VPVNP.C_reading_thm_1_1
#print axioms TargetA.VPVNP.A_reading_cor_1_2
#print axioms TargetA.VPVNP.B_reading_cor_1_2
#print axioms TargetA.VPVNP.C_reading_cor_1_2_false
#print axioms TargetA.VPVNP.C_reading_cor_1_2_strict
#print axioms TargetA.VPVNP.A_reading_thm_1_4
#print axioms TargetA.VPVNP.B_reading_thm_1_4
#print axioms TargetA.VPVNP.C_reading_thm_1_4
#print axioms TargetA.VPVNP.C_reading_thm_1_4'
