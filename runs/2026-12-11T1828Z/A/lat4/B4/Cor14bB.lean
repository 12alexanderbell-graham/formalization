import B4.Cor14aB

/-!
# A5 paper 4: blind reader B's Corollary 1.4 (b) from Anthropic's frozen `Corollary_1_4b` (run 2026-12-11T1828Z)

The proof of `cor14a_B` with the dimension factor `k = largestExponent c₀ n` (reader B's `kmax c₀ n` for `n ≥ 3`,
bridge `Bridge4.largestExponent_B`, run 0228Z) and the factor `n (ln n)^(3/2 + 1/c₀)`. The frozen corollary's first
conjunct (`k = Θ(ln n / ln ln n)`) is not used. `AdvPPTBb c₀` is the type of `B4.advB_ppt_largest c₀`; the closure
module supplies it.
-/

noncomputable section

namespace B4

open ReaderLat4B Machine4 Filter

/-- The type of `B4.advB_ppt_largest c₀` (a hypothesis here; the closure module supplies the theorem). -/
def AdvPPTBb (c₀ : ℕ) : Prop := ∀ A : PPTAdversary,
    QL.Cryptography.PPTInParameter (X := Rev4.View (QL.P04.largestExponent c₀)) (Y := fun _ => Bool)
      (fun n v => Bridge4.advB n (QL.P04.largestExponent c₀ n) A.acc v)

theorem cor14b_B (hcor : QL.P04.Corollary_1_4b) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (hppt : AdvPPTBb c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : PPTAdversary,
      {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n (kmax c₀ n)}.Infinite →
      ∃ (M : OracleTM) (a e : ℕ),
        {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n (kmax c₀ n) ∧
          ¬ GapSolverAt M a e n
            (C * (n : ℝ) * (Real.log n) ^ ((3 : ℝ) / 2 + 1 / c₀))}.Finite := by
  obtain ⟨_, _, C, h1, _⟩ := hcor c hc c₀ hc₀
  refine ⟨(C : ℝ) + 1, by positivity, fun A _ => ?_⟩
  obtain ⟨alg, hpoly, hev⟩ := h1 _ (hppt A)
  obtain ⟨kk, Q, _, M, e, hH, hsol⟩ := Fwd4.turing_of_algorithm hex hfp alg hpoly
  obtain ⟨M', a, E, hlaw⟩ := anth_to_otmB_gap M e hH
  refine ⟨M', a, E, ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine (Set.finite_lt_nat (max N0 4)).subset ?_
  rintro n ⟨h4, hadv, hns⟩
  by_contra hlt
  simp only [Set.mem_setOf_eq, not_lt] at hlt
  apply hns
  have hwin := (winsB_iff c (QL.P04.largestExponent c₀ n) n (by omega) A).2
    (by rw [Bridge4.largestExponent_B c₀ n (by omega)]; exact hadv)
  have hsolves := hN0 n (le_of_max_le_left hlt) hwin
  refine gapSolver_of M e M' a E n _ _ (fun d hd => ?_) (hlaw n) (hsol n _ hsolves)
  have hf : 0 ≤ (n : ℝ) * Real.log n ^ ((3 : ℝ) / 2 + 1 / c₀) := by
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
  have : (C : ℝ) * ((n : ℝ) * Real.log n ^ ((3 : ℝ) / 2 + 1 / c₀)) * d ≤
      ((C : ℝ) + 1) * ((n : ℝ) * Real.log n ^ ((3 : ℝ) / 2 + 1 / c₀)) * d := by
    apply mul_le_mul_of_nonneg_right _ hd'
    exact mul_le_mul_of_nonneg_right (by linarith) hf
  simpa [mul_assoc] using this

example (hcor : QL.P04.Corollary_1_4b) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (hppt : AdvPPTBb c₀) :
    type_of% (reading_cor_1_4b c hc c₀ hc₀) :=
  cor14b_B hcor hex hfp c hc c₀ hc₀ hppt

#print axioms cor14b_B

end B4
