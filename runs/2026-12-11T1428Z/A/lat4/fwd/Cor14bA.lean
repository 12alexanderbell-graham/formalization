import Fwd4.Cor14aA

/-!
# A5 paper 4: blind reader A's Corollary 1.4 (b) from Anthropic's frozen `Corollary_1_4b` (run 2026-12-11T1428Z)

The proof of `cor14a_A` with the dimension factor `k = largestExponent c₀ n` (reader A's `kOf c₀ n`, bridge
`Bridge4.largestExponent_A`, run 0228Z) and the factor `n (ln n)^(3/2 + 1/c₀)`. The frozen corollary's first conjunct
(`k = Θ(ln n / ln ln n)`) is not used. `AdvPPTb c₀` is the type of `Rev4.advA_ppt (largestExponent c₀) …` (run 1228Z)
with this run's `StrFP` for that `k` (`Fwd4.StrFPb`); the closure module supplies it.
-/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4 Filter

/-- The type of run 1228Z's `Rev4.advA_ppt (largestExponent c₀)` (taken as a hypothesis here so that this module does not need
Anthropic's `QL.Consistency.Turing.Promise`; the closure module supplies the theorem). -/
def AdvPPTb (c₀ : ℕ) : Prop := ∀ (Adv : POTM), PolyTime Adv →
    QL.Cryptography.PPTInParameter (X := Rev4.View (QL.P04.largestExponent c₀)) (Y := fun _ => Bool)
      (fun _ v => Bridge4.advA (fun w => outProb Adv noOracle w true) v)

theorem cor14b_A (hcor : QL.P04.Corollary_1_4b) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (hppt : AdvPPTb c₀) :
    ∃ C : ℝ, ∀ Adv : POTM, PolyTime Adv →
      Set.Infinite {n : ℕ | 4 ≤ n ∧
        indcpaAdvantage (kOf c₀ n * n) (cor14m (kOf c₀ n) n) (2 ^ n)
          (cor14alpha (kOf c₀ n) n) Adv ≥ (n : ℝ) ^ (-c)} →
      ∃ M : POTM, PolyTime M ∧
        Set.Finite {n : ℕ | 4 ≤ n ∧
          indcpaAdvantage (kOf c₀ n * n) (cor14m (kOf c₀ n) n) (2 ^ n)
          (cor14alpha (kOf c₀ n) n) Adv ≥ (n : ℝ) ^ (-c) ∧
          ¬ SolvesGapSVP M noOracle n
              (C * n * Real.log n ^ ((3 : ℝ) / 2 + 1 / (c₀ : ℝ)))} := by
  obtain ⟨_, _, C, h1, _⟩ := hcor c hc c₀ hc₀
  refine ⟨(C : ℝ), fun Adv hAdv _ => ?_⟩
  obtain ⟨alg, hpoly, hev⟩ := h1 _ (hppt Adv hAdv)
  obtain ⟨kk, Q, _, M, e, hH, hsol⟩ := turing_of_algorithm hex hfp alg hpoly
  obtain ⟨M', hpt, hlaw⟩ := anth_to_potm_gap M e hH
  refine ⟨M', hpt, ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine (Set.finite_lt_nat (max N0 2)).subset ?_
  rintro n ⟨h4, hadv, hns⟩
  by_contra hlt
  simp only [Set.mem_setOf_eq, not_lt] at hlt
  apply hns
  have hwin := (Rev4.wins_iff c (QL.P04.largestExponent c₀ n) n (by omega) Adv).2
    (by rw [Bridge4.largestExponent_A c₀ n hc₀]; exact hadv)
  have hsolves := hN0 n (le_of_max_le_left hlt) hwin
  intro B hB d hd hprom
  set Bf : QL.RatMatrix n n := Matrix.of fun i j => B j i with hBf
  have hind : QL.Common.HasIndependentColumns Bf := by
    unfold QL.Common.HasIndependentColumns
    convert hB using 1
    ext j i
    rfl
  have hd' : (0 : ℚ) < d := hd
  obtain ⟨τ, hτ, hl⟩ := hlaw n B d hind hd'
  have hT := hsol n _ hsolves (Bf, d) hind hd' τ hτ (Kof noOracle) (kof_short noOracle)
  have hlam : lambda1 B = QL.Euclid.successiveMinimum (QL.Common.latticeOf Bf) 1 := (Bridge4.lambda1_A Bf).symm
  obtain ⟨hlt1, hlf⟩ := hl noOracle
  unfold correctProb
  split_ifs with hle
  · rw [hlt1]
    exact hT.1 (by rw [← hlam]; exact_mod_cast hle)
  · refine le_trans (hT.2 ?_) hlf
    rw [← hlam]
    rcases hprom with h | h
    · exact absurd h hle
    · have : (C : ℝ) * ((n : ℝ) * Real.log n ^ (3 / 2 + 1 / (c₀ : ℝ))) * (d : ℝ) =
          (C : ℝ) * n * Real.log n ^ ((3 : ℝ) / 2 + 1 / (c₀ : ℝ)) * d := by ring
      rw [this]; exact h

example (hcor : QL.P04.Corollary_1_4b) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (hppt : AdvPPTb c₀) : type_of% (reading_cor_1_4b c hc c₀ hc₀) :=
  cor14b_A hcor hex hfp c hc c₀ hc₀ hppt

#print axioms cor14b_A

end Fwd4
