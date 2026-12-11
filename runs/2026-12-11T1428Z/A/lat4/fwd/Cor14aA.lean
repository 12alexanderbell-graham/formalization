import Fwd4.Compose3
import Fwd4.Frozen
import Rev4.RevDefs2
import Rev4.RevWins
import Closure.Bridge4Lambda

/-!
# A5 paper 4: blind reader A's Corollary 1.4 (a) from Anthropic's frozen `Corollary_1_4a` (run 2026-12-11T1428Z)

`cor14a_A` proves reader A's `reading_cor_1_4a` (statement copied verbatim from
`runs/2026-12-11T0028Z/A/lat4/A/reading.lean:414`) from three hypotheses that the closure module discharges with
Anthropic's own theorems: the frozen corollary (`QL.P04.corollary_1_4a`), the exact type of `exists_tests`
(`QL.Common.PolyOracleProgram.exists_tests`) and `FP` of the constant `0` (`(QL.Poly.const 0).fp`).

The chain, for every reader-A adversary `Adv` with `PolyTime`:
1. `Rev4.advA_ppt_const` (run 1228Z; the hypothesis `AdvPPT k`): `Adv`'s acceptance probability is a frozen `PPTInParameter` adversary, so the
   frozen corollary hands back an oracle-free `PolyOracleProgram` with `PolynomialOnBases` that solves GapSVP within
   `C · n^(1+1/k) (ln n)^(1+2/k)` for all large `n` at which the adversary wins.
2. `turing_of_algorithm` (W3): that program is an Anthropic oracle Turing machine (by `exists_tests`).
3. `anth_to_potm_gap` (this run): that machine is a reader-A `POTM` with `PolyTime` (clocked, W1) on reader A's input
   (translator W2), with the same law on well-formed instances.
4. `Rev4.wins_iff` (run 1228Z) turns reader A's advantage condition into the frozen `Wins`; `Bridge4.lambda1_A` (run
   0228Z) reader A's `λ₁` into the frozen `successiveMinimum`.
The set of ranks where the advantage is large and the machine fails is then below the frozen `∀ᶠ` threshold, so finite.
Reader A's hypothesis `Set.Infinite …` is not used (the frozen statement is uniform in `n`).
-/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4 Filter

theorem kof_short (O : StatelessOracle) : (Kof O).Short QL.OracleTuring.testBits := by
  intro l s a ha
  simp only [Kof, PMF.support_map, Set.mem_image] at ha
  obtain ⟨b, -, rfl⟩ := ha
  refine ⟨by cases b <;> decide, Or.inr ⟨QL.enc b, rfl⟩⟩

/-- The type of run 1228Z's `Rev4.advA_ppt_const k` (taken as a hypothesis here so that this module does not need
Anthropic's `QL.Consistency.Turing.Promise`; the closure module supplies the theorem). -/
def AdvPPT (k : ℕ) : Prop := ∀ (Adv : POTM), PolyTime Adv →
    QL.Cryptography.PPTInParameter (X := Rev4.View (fun _ => k)) (Y := fun _ => Bool)
      (fun _ v => Bridge4.advA (fun w => outProb Adv noOracle w true) v)

theorem cor14a_A (hcor : QL.P04.Corollary_1_4a) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) (hppt : AdvPPT k) :
    ∃ C : ℝ, ∀ Adv : POTM, PolyTime Adv →
      Set.Infinite {n : ℕ | 4 ≤ n ∧
        indcpaAdvantage (k * n) (cor14m k n) (2 ^ n) (cor14alpha k n) Adv ≥ (n : ℝ) ^ (-c)} →
      ∃ M : POTM, PolyTime M ∧
        Set.Finite {n : ℕ | 4 ≤ n ∧
          indcpaAdvantage (k * n) (cor14m k n) (2 ^ n) (cor14alpha k n) Adv ≥ (n : ℝ) ^ (-c) ∧
          ¬ SolvesGapSVP M noOracle n
              (C * (n : ℝ) ^ (1 + (1 : ℝ) / k) * Real.log n ^ (1 + (2 : ℝ) / k))} := by
  obtain ⟨_, C, h1, _⟩ := hcor c hc k hk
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
  have hwin := (Rev4.wins_iff c k n (by omega) Adv).2 hadv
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
    · have : (C : ℝ) * ((n : ℝ) ^ (1 + 1 / (k : ℝ)) * Real.log n ^ (1 + 2 / (k : ℝ))) * (d : ℝ) =
          (C : ℝ) * (n : ℝ) ^ (1 + (1 : ℝ) / k) * Real.log n ^ (1 + (2 : ℝ) / k) * d := by ring
      rw [this]; exact h

example (hcor : QL.P04.Corollary_1_4a) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) (hppt : AdvPPT k) : type_of% (reading_cor_1_4a c hc k hk) :=
  cor14a_A hcor hex hfp c hc k hk hppt

#print axioms cor14a_A

end Fwd4
