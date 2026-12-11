import B4.FwdB
import B4.CoinLawB
import Fwd4.Frozen
import Closure.Bridge4Regev
import Closure.Bridge4Lambda

/-!
# A5 paper 4: blind reader B's Corollary 1.4 (a) from Anthropic's frozen `Corollary_1_4a` (run 2026-12-11T1828Z)

`cor14a_B` proves reader B's `reading_cor_1_4a` (`runs/2026-12-11T0028Z/A/lat4/B/reading.lean`) from four hypotheses
that the closure module discharges with Anthropic's theorems and ours: the frozen corollary (`QL.P04.corollary_1_4a`),
the exact type of `exists_tests` (`QL.Fwd4ExistsTests`), `FP` of the constant `0` (`(QL.Poly.const 0).fp`) and the
adversary link `AdvPPTB k` (`B4.advB_ppt_const k`).

The chain, for every reader-B adversary `A`:
1. `AdvPPTB k`: `A`'s acceptance probability is a frozen `PPTInParameter` adversary (`Bridge4.advB`), so the frozen
   corollary hands back an oracle-free `PolyOracleProgram` with `PolynomialOnBases` that solves GapSVP within
   `C · n^(1+1/k) (ln n)^(1+2/k)` (`C : ℕ`) for all large `n` at which the adversary wins.
2. `Fwd4.turing_of_algorithm` (run 1428Z): that program is an Anthropic oracle Turing machine (by `exists_tests`).
3. `anth_to_otmB_gap`: that machine is a reader-B `OracleTM` on reader B's word `encGap [n] [d] B`, within
   `a · |w|^E` steps on every instance with `det B ≠ 0`, `d > 0`, with the same law.
4. `winsB_iff`: reader B's advantage condition is the frozen `Wins` (`Bridge4.regev_B`, run 0228Z); `Bridge4.lambda1_B`
   reader B's `λ₁`.
Reader B asks for `C > 0`: the witness is `C + 1`, and a solver within `C · f` is one within `(C + 1) · f` (`f ≥ 0`,
`d > 0`: the promise only shrinks). Reader B's hypothesis `Set.Infinite …` is not used.
-/

noncomputable section

namespace B4

open ReaderLat4B Machine4 Filter

/-- The oracle that rejects every query, as a `StatelessOracle`. -/
def noOracleS : StatelessOracle := ⟨noOracle, fun _ => le_refl 0, fun _ => zero_le_one⟩


theorem kof_shortB (O : ReaderLat4A.StatelessOracle) : (Kof O).Short QL.OracleTuring.testBits := by
  intro l s a ha
  simp only [Kof, PMF.support_map, Set.mem_image] at ha
  obtain ⟨b, -, rfl⟩ := ha
  refine ⟨by cases b <;> decide, Or.inr ⟨QL.enc b, rfl⟩⟩

theorem acc_bounds (A : PPTAdversary) (w : List Sym) : 0 ≤ A.acc w ∧ A.acc w ≤ 1 :=
  pAcc_bounds A.M w noOracle noOracle_bounds _ _

/-- The frozen winning condition of a reader-B adversary is reader B's advantage condition. -/
theorem winsB_iff (c : ℝ) (k n : ℕ) (hn : 2 ≤ n) (A : PPTAdversary) :
    ((n : ℝ) ^ (-c) ≤ QL.P04.cpaAdvantage (QL.P04.noiseRate k n) (Bridge4.advB n k A.acc)) ↔
      (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n k := by
  rw [Bridge4.regev_B n k hn A.acc (acc_bounds A)]

/-- The type of `B4.advB_ppt_const k` (a hypothesis here, so that this module does not need Anthropic's
`QL.Consistency.Turing.Promise`; the closure module supplies the theorem). -/
def AdvPPTB (k : ℕ) : Prop := ∀ A : PPTAdversary,
    QL.Cryptography.PPTInParameter (X := Rev4.View (fun _ => k)) (Y := fun _ => Bool)
      (fun n v => Bridge4.advB n k A.acc v)

/-- From a frozen solver within `γ` (Anthropic's machine) to reader B's `GapSolverAt` within `γ' ≥ γ`. -/
theorem gapSolver_of {kk : ℕ} {Q : Type} [Finite Q] (M : QL.OracleTuring kk Q) (e : ℕ) (M' : OracleTM) (a E n : ℕ)
    (γ γ' : ℝ) (hγ : ∀ d : ℚ, 0 < d → γ * d ≤ γ' * d)
    (hlaw : ∀ (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ),
      QL.Common.HasIndependentColumns (B : QL.RatMatrix n n) → 0 < d →
      RunsWithin M' (encGap [n] [d] B) (a * (encGap [n] [d] B).length ^ E) ∧
      ∃ τ : ℕ, (QL.bitSize ((B : QL.RatMatrix n n), d) + 2) ^ e ≤ τ ∧
        ∀ O : StatelessOracle,
          pAcc M' (encGap [n] [d] B) O.acc (a * (encGap [n] [d] B).length ^ E) true =
            (((M.law τ (QL.bitsOf ((B : QL.RatMatrix n n), d)) (Kof (oA O))).map (·.1))
              (some (QL.bitsOf true))).toReal ∧
          (((M.law τ (QL.bitsOf ((B : QL.RatMatrix n n), d)) (Kof (oA O))).map (·.1))
              (some (QL.bitsOf false))).toReal ≤
            pAcc M' (encGap [n] [d] B) O.acc (a * (encGap [n] [d] B).length ^ E) false)
    (hsol : ∀ y : QL.RatMatrix n n × ℚ, QL.Common.HasIndependentColumns y.1 → 0 < y.2 → ∀ τ : ℕ,
      (QL.bitSize y + 2) ^ e ≤ τ → ∀ K : QL.StringOracle, K.Short QL.OracleTuring.testBits →
        (QL.Euclid.successiveMinimum (QL.Common.latticeOf y.1) 1 ≤ y.2 →
          (2 : ℝ) / 3 ≤ (((M.law τ (QL.bitsOf y) K).map (·.1)) (some (QL.bitsOf true))).toReal) ∧
        (γ * y.2 < QL.Euclid.successiveMinimum (QL.Common.latticeOf y.1) 1 →
          (2 : ℝ) / 3 ≤ (((M.law τ (QL.bitsOf y) K).map (·.1)) (some (QL.bitsOf false))).toReal)) :
    GapSolverAt M' a E n γ' := by
  intro B d hB hd
  have hind : QL.Common.HasIndependentColumns (B : QL.RatMatrix n n) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hB
  obtain ⟨hrun, τ, hτ, hl⟩ := hlaw B d hind hd
  refine ⟨hrun, fun hprom => ?_⟩
  have hT := hsol ((B : QL.RatMatrix n n), d) hind hd τ hτ (Kof (oA noOracleS)) (kof_shortB _)
  have hlam : lam1 B = QL.Euclid.successiveMinimum (QL.Common.latticeOf (B : QL.RatMatrix n n)) 1 :=
    (Bridge4.lambda1_B B).symm
  obtain ⟨hlt1, hlf⟩ := hl noOracleS
  have hlt1' : pAcc M' (encGap [n] [d] B) noOracle (a * (encGap [n] [d] B).length ^ E) true = _ := hlt1
  have hlf' : _ ≤ pAcc M' (encGap [n] [d] B) noOracle (a * (encGap [n] [d] B).length ^ E) false := hlf
  unfold pCorrect
  split_ifs with hle
  · rw [hlt1']
    exact hT.1 (by rw [← hlam]; exact hle)
  · refine le_trans (hT.2 ?_) hlf'
    rw [← hlam]
    rcases hprom with h | h
    · exact absurd h hle
    · exact lt_of_le_of_lt (hγ d hd) h

theorem cor14a_B (hcor : QL.P04.Corollary_1_4a) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) (hppt : AdvPPTB k) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : PPTAdversary,
      {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n k}.Infinite →
      ∃ (M : OracleTM) (a e : ℕ),
        {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n k ∧
          ¬ GapSolverAt M a e n
            (C * (n : ℝ) ^ ((1 : ℝ) + 1 / k) * (Real.log n) ^ ((1 : ℝ) + 2 / k))}.Finite := by
  obtain ⟨_, C, h1, _⟩ := hcor c hc k hk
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
  have hwin := (winsB_iff c k n (by omega) A).2 hadv
  have hsolves := hN0 n (le_of_max_le_left hlt) hwin
  refine gapSolver_of M e M' a E n _ _ (fun d hd => ?_) (hlaw n) (hsol n _ hsolves)
  have hf : 0 ≤ (n : ℝ) ^ ((1 : ℝ) + 1 / k) * Real.log n ^ ((1 : ℝ) + 2 / k) := by
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
  have : (C : ℝ) * ((n : ℝ) ^ ((1 : ℝ) + 1 / k) * Real.log n ^ ((1 : ℝ) + 2 / k)) * d ≤
      ((C : ℝ) + 1) * ((n : ℝ) ^ ((1 : ℝ) + 1 / k) * Real.log n ^ ((1 : ℝ) + 2 / k)) * d := by
    apply mul_le_mul_of_nonneg_right _ hd'
    exact mul_le_mul_of_nonneg_right (by linarith) hf
  simpa [mul_assoc] using this

example (hcor : QL.P04.Corollary_1_4a) (hex : QL.Fwd4ExistsTests)
    (hfp : QL.FP (fun i : (Σ n, QL.RatMatrix n n × ℚ) => i.2) (fun _ => 0))
    (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) (hppt : AdvPPTB k) : type_of% (reading_cor_1_4a c hc k hk) :=
  cor14a_B hcor hex hfp c hc k hk hppt

#print axioms cor14a_B

end B4
