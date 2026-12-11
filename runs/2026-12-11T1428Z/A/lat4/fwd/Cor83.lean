import Fwd4.Compose4
import Fwd4.Defs83
import Closure.Bridge4Lambda
import Closure.Bridge4Lwe
import Fwd4.Cor83A

/-!
# A5 paper 4: blind reader A's Corollary 8.3 from Anthropic's `moduli_turing` (writer W5, run 2026-12-11T1428Z)

`cor83_A` proves reader A's `reading_cor_8_3` (statement copied verbatim from
`runs/2026-12-11T0028Z/A/lat4/A/reading.lean:443`) from the exact type of Anthropic's `moduli_turing`
(`QL.P04.End.Fwd4ModuliTuring`) and the types of writer W4's `fp_nat_of_ptc`/`fp_rat_of_ptc` (`hN`, `hR`).

The chain, for `q' m' β β2`:
1. frozen numbers `q n = max (q' n) 1` (so `NeZero`; `= q' n` where reader A asks `1 ≤ q' n`), `m'`, `b = β2`, in `FP`
   by `hN`, `hR` and Anthropic's `Poly` (`fp_triple`, `Cor83A.lean`);
2. `TuringModuli` gives an oracle Turing machine `M` with `TuringHalts`; `anth_to_potm_gapq` (`Compose4.lean`) a
   reader-A `POTM` with `PolyTime` and the same law on well-formed inputs, with the oracle `Kof (ocomp O f)`;
3. for large `n`: `Admissible` from reader A's conditions (`√(β2 n) = β n`, `dim c₀ n = (kOf c₀ n · n + 3) n` by
   `Bridge4.largestExponent_A`); reader A's oracle `O` as the frozen test `testA O` (`Bridge4.lwe_A` for the advantage,
   `obeys83` for the string oracle, as run 0428Z's `Thm12.lean`); `GapAnswered` and `Bridge4.lambda1_A` give reader
   A's `correctProb`.
-/

noncomputable section

namespace Fwd4

open ReaderLat4A Machine4

/-! ## 1. Probabilities (copied from run 0428Z's `Thm12.lean`) -/

theorem c83_prob_singleton {γ : Type} (μ : PMF γ) (y : γ) : μ.prob {y} = (μ y).toReal :=
  congrArg ENNReal.toReal (PMF.toOuterMeasure_apply_singleton μ y)

theorem c83_prob_eq_apply {γ : Type} (μ : PMF γ) (y : γ) : μ.prob {o | o = y} = (μ y).toReal :=
  congrArg ENNReal.toReal (PMF.toOuterMeasure_apply_singleton μ y)

theorem c83_map_some_apply (p : PMF Bool) (y : Bool) : (p.map some) (some y) = p y := by
  rw [PMF.map_apply, tsum_eq_single y (fun b hb => by simp [Ne.symm hb])]
  simp

theorem c83_bind_map_some_prob {X : Type} (ν : PMF X) (D : X → PMF Bool) :
    (ν.bind fun s => (D s).map some).prob {o | o = some true} = (ν.bind D).prob {true} := by
  rw [c83_prob_eq_apply, c83_prob_singleton, ← PMF.map_bind, c83_map_some_apply]

/-! ## 2. The advantage of the frozen test (run 0428Z's `good_of_lweAdvantage`, any threshold) -/

theorem c83_good {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : StatelessOracle) (t : ℝ)
    (hadv : lweAdvantage n' m q α O ≥ t) :
    t ≤ |QL.Common.RandomFunction.signedAdvantage
      (fun s => (Bridge4.testA (n' := n') (m := m) (q := q) O s).map some)
      (QL.Common.lweRounded n' m q α) (PMF.uniformOfFintype _)| := by
  have h := Bridge4.lwe_A (n' := n') (m := m) (q := q) α hα O
  unfold QL.Common.LWETest.advantage QL.Cryptography.testAdvantage QL.Cryptography.signedAdvantage
    QL.Cryptography.acceptProbability at h
  unfold QL.Common.RandomFunction.signedAdvantage QL.Common.RandomFunction.accepts
  rw [c83_bind_map_some_prob, c83_bind_map_some_prob, h]
  exact hadv

/-! ## 3. The oracle `Kof (ocomp O f)` obeys the spec of the frozen test (run 0428Z's `obeysT`, any `n' m q`) -/

theorem obeys83 {n' m q : ℕ} [NeZero q] (O : StatelessOracle) (f : List Bool → List Bool)
    (hf : ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val))) :
    (Kof (ocomp O f)).Obeys QL.OracleTuring.testBits
      (QL.Common.RandomFunction.spec
        (fun s => (Bridge4.testA (n' := n') (m := m) (q := q) O s).map some :
          QL.Common.RandomFunction (QL.Common.Samples (ZMod q) (ZMod q) m n') fun _ => Bool)) := by
  have hinj : Function.Injective (QL.bitsOf : Bool → List Bool) := by
    intro a b h; cases a <;> cases b <;> simp_all [QL.bitsOf, QL.Enc.enc, QL.BinaryTree.bit,
      QL.BinaryTree.prefixCode]
  constructor
  · intro l s a ha
    simp only [Kof, PMF.support_map, Set.mem_image] at ha
    obtain ⟨b, -, rfl⟩ := ha
    refine ⟨?_, Or.inr ⟨QL.enc b, rfl⟩⟩
    cases b <;> decide
  · intro l q
    refine ⟨_, rfl, fun y _ => ?_⟩
    simp only [Kof, ocomp, hf]
    rw [PMF.map_apply, PMF.map_apply]
    unfold Bridge4.testA Bridge4.clampP Machine4.clampP
    congr 1; ext b
    by_cases hb : b = y
    · subst hb; simp
    · have h1 : ¬ QL.bitsOf y = QL.bitsOf b := fun h => hb (hinj h).symm
      simp [Ne.symm hb, h1]

/-! ## 4. The numbers -/

theorem c83_dim (c₀ n : ℕ) (hc₀ : 1 ≤ c₀) : QL.P04.End.dim c₀ n = (kOf c₀ n * n + 3) * n := by
  rw [← Bridge4.largestExponent_A c₀ n hc₀]; rfl

/-! ## 5. The glue -/

theorem cor83_A (hmod : QL.P04.End.Fwd4ModuliTuring)
    (hN : ∀ q : ℕ → ℕ, PolyTimeComputable (fun n => encNat (q n)) → QL.FP QL.unary q)
    (hR : ∀ b : ℕ → ℚ, PolyTimeComputable (fun n => encRat (b n)) → QL.FP QL.unary b)
    (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c') (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    ∃ C : ℝ, ∀ (q' m' : ℕ → ℕ) (β : ℕ → ℝ) (β2 : ℕ → ℚ),
      (∀ᶠ n in Filter.atTop,
        1 ≤ q' n ∧ q' n ≤ 2 ^ n ∧ 1 ≤ m' n ∧ (m' n : ℝ) ≤ (n : ℝ) ^ c' ∧
        β n ^ 2 = ((β2 n : ℚ) : ℝ) ∧ (n : ℝ) ^ (-c) ≤ β n ∧ β n < 1 ∧
        β n * q' n ≥ 2 * Real.sqrt ((n : ℝ) * ((kOf c₀ n * n + 3) * n : ℕ))) →
      PolyTimeComputable (fun n => encNat (q' n)) →
      PolyTimeComputable (fun n => encNat (m' n)) →
      PolyTimeComputable (fun n => encRat (β2 n)) →
      ∃ M : POTM, PolyTime M ∧
        ∀ᶠ n in Filter.atTop, ∀ O : StatelessOracle,
          lweAdvantage ((kOf c₀ n * n + 3) * n) (m' n) (q' n) (β n) O ≥ (n : ℝ) ^ (-c') →
            SolvesGapSVP M O n (C * n * Real.log n ^ ((3 : ℝ) / 2 + (1 + c) / (c₀ : ℝ))) := by
  obtain ⟨C, n₀, hT⟩ := hmod (c := c) c' (c₀ := c₀) hc hc₀
  refine ⟨C, fun q' m' β β2 hev hq hm hb => ?_⟩
  unfold QL.P04.End.TuringModuli at hT
  have hfp := fp_triple q' m' β2 (hN _ hq) (hN _ hm) (hR _ hb)
  have hinst : ∀ n, NeZero (max (q' n) 1) := fun n => ⟨by omega⟩
  obtain ⟨kk, Q, hQ, M, e, hH, hsol⟩ := @hT (fun n => max (q' n) 1) m' hinst β2 hfp
  have : Finite Q := hQ
  obtain ⟨f, M', hpt, hf, hlaw⟩ := anth_to_potm_gapq M e hH
  refine ⟨M', hpt, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop (max n₀ 1)] with n hn hn1 O hadv
  obtain ⟨h1q, hq2, h1m, hmc, hβ2, hβc, hβ1, hβq⟩ := hn
  have hn₀ : n₀ ≤ n := le_of_max_le_left hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_of_max_le_right hn1
    exact_mod_cast this
  have hβpos : 0 < β n := lt_of_lt_of_le (Real.rpow_pos_of_pos hnpos _) hβc
  have hsq : Real.sqrt ((β2 n : ℚ) : ℝ) = β n := by rw [← hβ2, Real.sqrt_sq hβpos.le]
  have hqq : max (q' n) 1 = q' n := max_eq_left h1q
  have hdim := c83_dim c₀ n hc₀
  have hadm : QL.P04.End.Admissible c c' c₀ n (max (q' n) 1) (m' n) (β2 n) :=
    { q_le := by rw [hqq]; exact hq2
      one_le_m := h1m
      m_le := hmc
      le_b := by rw [hsq]; exact hβc
      b_lt := by rw [hsq]; exact hβ1
      le_q := by rw [hsq, hqq, hdim]; exact hβq }
  have hadv' : lweAdvantage (QL.P04.End.dim c₀ n) (m' n) (max (q' n) 1) (Real.sqrt ((β2 n : ℚ) : ℝ)) O ≥
      (n : ℝ) ^ (-c') := by
    rw [hqq, hdim, hsq]; exact hadv
  have hgood := c83_good (n' := QL.P04.End.dim c₀ n) (m := m' n) (q := max (q' n) 1) _
    (by rw [hsq]; exact hβpos) O _ hadv'
  have hsolO := hsol n hn₀ hadm _ hgood
  intro B hB d hd hprom
  set Bf : QL.RatMatrix n n := Matrix.of fun i j => B j i with hBf
  have hind : QL.Common.HasIndependentColumns Bf := by
    unfold QL.Common.HasIndependentColumns
    convert hB using 1
    ext j i
    rfl
  have hd' : (0 : ℚ) < d := hd
  obtain ⟨τ, hτ, hl⟩ := hlaw n B d hind hd'
  have hTests := hsolO (Bf, d) hind hd'
  have hRuns := hTests τ (by
    have : ((QL.bitSize (Bf, d) + 2) ^ e : ℕ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    push_cast at this
    simpa using this)
  obtain ⟨μ, hΦ, hμ⟩ := hRuns.output (Kof (ocomp O f)) (obeys83 O f hf)
  obtain ⟨hlt1, hlf⟩ := hl O
  have hlam : lambda1 B = QL.Euclid.successiveMinimum (QL.Common.latticeOf Bf) 1 :=
    (Bridge4.lambda1_A Bf).symm
  unfold correctProb
  split_ifs with hle
  · rw [hlt1, hμ true, ← c83_prob_singleton]
    exact hΦ.1 (by rw [← hlam]; exact_mod_cast hle)
  · rw [hμ false, ← c83_prob_singleton] at hlf
    refine le_trans (hΦ.2 ?_) hlf
    rw [← hlam]
    rcases hprom with h | h
    · exact absurd h hle
    · exact h

example (hmod : QL.P04.End.Fwd4ModuliTuring)
    (hN : ∀ q : ℕ → ℕ, PolyTimeComputable (fun n => encNat (q n)) → QL.FP QL.unary q)
    (hR : ∀ b : ℕ → ℚ, PolyTimeComputable (fun n => encRat (b n)) → QL.FP QL.unary b)
    (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c') (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    type_of% (reading_cor_8_3 c c' hc hc' c₀ hc₀) :=
  cor83_A hmod hN hR c c' hc hc' c₀ hc₀

#print axioms Fwd4.cor83_A

end Fwd4
