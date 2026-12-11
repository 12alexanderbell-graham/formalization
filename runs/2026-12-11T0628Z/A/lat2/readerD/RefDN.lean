import Readings.Lat2D

/-! Referee scratch for reader D (Corollary 18.2).  Non-vacuity checks of hypotheses. -/

namespace ReaderLat2D.RefDN

open ReaderLat2D

/-- `Hyp` is satisfiable: `n = 2, m = 50, γ' = 1`.
`(7·50^{3/2})^{2/50} = (1750·√2)^{1/25} ≤ √2 = 0.2·√50`, since `1750·√2 ≤ √2^25 = 4096·√2`. -/
theorem hyp_2_50_1 : Hyp 2 50 1 := by
  have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h50 : Real.sqrt 50 = 5 * Real.sqrt 2 := by
    rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hm32 : (50 : ℝ) ^ (3 / 2 : ℝ) = 50 * Real.sqrt 50 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  refine ⟨le_refl _, by norm_num, le_refl _, ?_, ?_⟩
  · push_cast
    exact one_le_pow₀ (by norm_num)
  · push_cast
    rw [hm32, h50]
    have hR : (0.2 : ℝ) * (5 * Real.sqrt 2) = Real.sqrt 2 := by ring
    rw [hR]
    have hbase : (0 : ℝ) ≤ 7 * 1 * (50 * (5 * Real.sqrt 2)) := by positivity
    have hexp : ((2 : ℝ) / 50) = (25 : ℝ)⁻¹ := by norm_num
    rw [hexp]
    rw [Real.rpow_inv_le_iff_of_pos hbase hs2 (by norm_num)]
    have h25 : Real.sqrt 2 ^ (25 : ℝ) = 4096 * Real.sqrt 2 := by
      rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : Real.sqrt 2 ^ 25 = (Real.sqrt 2 * Real.sqrt 2) ^ 12 * Real.sqrt 2 := by ring
      rw [this, hsq]; norm_num
    rw [h25]
    nlinarith

/-- The GapSVP specification always admits a correct answer when `γ ≥ 1` (so `SolvesGapSVP` does
not repeat the earlier vacuity): answer `λ₁ ≤ d`. -/
theorem honest_answer_correct {N : ℕ} (γ : ℝ) (hγ : 1 ≤ γ) (B : Matrix (Fin N) (Fin N) ℚ) (d : ℚ)
    (hd : 0 < d) : GapSVPCorrect γ B d (decide (lam1 (latticeOf B) ≤ d)) := by
  constructor
  · intro h
    have h' : lam1 (latticeOf B) ≤ d := by simpa using h
    have : (d : ℝ) ≤ γ * d := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      nlinarith
    linarith
  · intro h
    have h' : ¬ lam1 (latticeOf B) ≤ d := by simpa using h
    exact lt_of_not_ge h'

/-- In a gap instance both answers are correct (the defect of the earlier reading is absent). -/
theorem gap_both_correct {N : ℕ} (γ : ℝ) (B : Matrix (Fin N) (Fin N) ℚ) (d : ℚ)
    (h1 : (d : ℝ) < lam1 (latticeOf B)) (h2 : lam1 (latticeOf B) ≤ γ * d) :
    GapSVPCorrect γ B d true ∧ GapSVPCorrect γ B d false := by
  refine ⟨⟨fun _ => h2, fun h => absurd h (by simp)⟩, ⟨fun h => absurd h (by simp), fun _ => h1⟩⟩

/-- The inverse-closure clause is met literally by the self-inverse gates (H, NOT, CNOT, Toffoli). -/
theorem not_selfadj : (⟨Gate.not.arity, Gate.not.mat.conjTranspose⟩ : Gate) = Gate.not := by
  unfold Gate.not
  congr 1
  ext x y
  simp [Matrix.conjTranspose_apply, eq_comm]

theorem cnot_selfadj : (⟨Gate.cnot.arity, Gate.cnot.mat.conjTranspose⟩ : Gate) = Gate.cnot := by
  unfold Gate.cnot
  congr 1
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have key : (y 0 = x 0 ∧ y 1 = xor (x 1) (x 0)) ↔ (x 0 = y 0 ∧ x 1 = xor (y 1) (y 0)) := by
    cases x 0 <;> cases y 0 <;> cases x 1 <;> cases y 1 <;> simp
  by_cases h : x 0 = y 0 ∧ x 1 = xor (y 1) (y 0)
  · rw [if_pos (key.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]; simp

theorem toffoli_selfadj :
    (⟨Gate.toffoli.arity, Gate.toffoli.mat.conjTranspose⟩ : Gate) = Gate.toffoli := by
  unfold Gate.toffoli
  congr 1
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have key : (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = xor (x 2) (x 0 && x 1)) ↔
      (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = xor (y 2) (y 0 && y 1)) := by
    cases x 0 <;> cases y 0 <;> cases x 1 <;> cases y 1 <;> cases x 2 <;> cases y 2 <;> simp
  by_cases h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = xor (y 2) (y 0 && y 1)
  · rw [if_pos (key.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]; simp

theorem hadamard_selfadj :
    (⟨Gate.hadamard.arity, Gate.hadamard.mat.conjTranspose⟩ : Gate) = Gate.hadamard := by
  unfold Gate.hadamard
  congr 1
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  have hs : star ((Real.sqrt 2 : ℂ)) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hc : (y 0 = true ∧ x 0 = true) ↔ (x 0 = true ∧ y 0 = true) := and_comm
  by_cases h : x 0 = true ∧ y 0 = true
  · rw [if_pos (hc.mpr h), if_pos h, star_div₀, hs]; simp
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, star_div₀, hs]; simp

/-- No junk `∀ br ∈ []`: the branch list of a program run is never empty, so `HaltsWithin` and the
`∀ br ∈ runProg …` clause of `EntriesComputable` are not vacuously true. -/
theorem stepBranch_ne_nil (G : List Gate) (P : Program) (br : Cfg × QState) :
    stepBranch G P br ≠ [] := by
  unfold stepBranch
  split
  · simp
  · simp
  · split <;> simp
  · simp
  · simp

theorem iter_ne_nil (G : List Gate) (P : Program) :
    ∀ (T : ℕ) (l : List (Cfg × QState)), l ≠ [] →
      (fun l => l.flatMap (stepBranch G P))^[T] l ≠ [] := by
  intro T
  induction T with
  | zero => intro l hl; simpa using hl
  | succ T ih =>
    intro l hl
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
    simp [List.flatMap_cons, stepBranch_ne_nil]

#print axioms hyp_2_50_1

theorem runProg_ne_nil (G : List Gate) (P : Program) (x : List Bool) (T : ℕ) :
    runProg G P x T ≠ [] :=
  iter_ne_nil G P T _ (by simp)

#print axioms runProg_ne_nil
#print axioms hadamard_selfadj
#print axioms toffoli_selfadj
#print axioms cnot_selfadj
#print axioms not_selfadj
#print axioms honest_answer_correct
#print axioms gap_both_correct

end ReaderLat2D.RefDN
