import Closure.Bridge3Defs

/-! # A5 paper 3 bridges, writer W5: reader B's LWE samples, solvers and distinguishers (Theorem B) -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3

/-- `toSamplesB` is a bijection. -/
def w5Equiv {k m q d : ℕ} :
    (Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) ≃ Samples (ZMod q) (ZMod (2 ^ d)) m k where
  toFun := toSamplesB
  invFun x := fun i => (x.1 i, ⟨(x.2 i).val, ZMod.val_lt _⟩)
  left_inv inst := by
    funext i
    refine Prod.ext rfl (Fin.ext ?_)
    simp [toSamplesB, ZMod.val_natCast, Nat.mod_eq_of_lt (inst i).2.isLt]
  right_inv x := by
    obtain ⟨A, v⟩ := x
    refine Prod.ext rfl (funext fun i => ?_)
    simp [toSamplesB]

theorem w5Equiv_apply {k m q d : ℕ} (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) :
    w5Equiv inst = toSamplesB inst := rfl

theorem w5_map_inj {α β : Type} (f : α → β) (hf : Function.Injective f) (p : PMF α) (a : α) :
    p.map f (f a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    simp [hf.eq_iff, Ne.symm hb]

/-- Scaling a centred Gaussian. -/
theorem w5_gauss (c α : ℝ) : realGaussian (c * α) = (realGaussian α).map (c * ·) := by
  unfold realGaussian
  rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  ring

/-- The digits of `⌊2^d x⌋ mod 2^d` are the first `d` binary digits of `frac x`. -/
theorem w5_floor_mod (d : ℕ) (x : ℝ) (j : ℕ) (hj : j < 2 ^ d) :
    ((⌊(2 : ℝ) ^ d * x⌋ : ℤ) : ZMod (2 ^ d)) = (j : ZMod (2 ^ d)) ↔ ReaderLat3B.lweTrunc d x = j := by
  unfold ReaderLat3B.lweTrunc
  have h0 : 0 ≤ (2 : ℝ) ^ d * Int.fract x := by positivity
  have hx : (2 : ℝ) ^ d * x = (2 : ℝ) ^ d * Int.fract x + (((2 : ℤ) ^ d * ⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    rw [← Int.self_sub_floor x]
    ring
  have hlt : ⌊(2 : ℝ) ^ d * Int.fract x⌋₊ < 2 ^ d := by
    rw [Nat.floor_lt h0]
    push_cast
    have := Int.fract_lt_one x
    have : (0 : ℝ) < 2 ^ d := by positivity
    nlinarith
  rw [hx, Int.floor_add_intCast, ← Int.natCast_floor_eq_floor h0]
  have h2 : ((2 : ZMod (2 ^ d)) ^ d) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ d)
  push_cast
  rw [h2, zero_mul, add_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hj]

theorem w5_meas (C : ℝ) : Measurable fun e : ℝ => ⌊C + e⌋ := Int.measurable_floor.comp (measurable_const_add C)

theorem w5_iid_apply {α : Type} (μ : PMF α) (m : ℕ) (x : Fin m → α) : iid μ m x = ∏ i, μ (x i) := rfl

/-- The mass of one frozen sample is reader B's. -/
theorem w5_sample {k q d : ℕ} [NeZero q] (α : ℝ) (s a : Fin k → ZMod q) (j : Fin (2 ^ d)) :
    ((uniformLaw (Fin k → ZMod q)).bind fun a =>
      (floorLaw (2 ^ d * α) (2 ^ d * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ d))))
        (a, ((j : ℕ) : ZMod (2 ^ d))) = ReaderLat3B.lweSampleWeight k q d α s a j := by
  rw [PMF.bind_apply, tsum_eq_single a]
  swap
  · intro a' ha'
    rw [PMF.map_apply]
    simp [Prod.ext_iff, Ne.symm ha']
  rw [PMF.uniformOfFintype_apply]
  unfold ReaderLat3B.lweSampleWeight
  congr 1
  · simp [ZMod.card]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hpre : (fun b : ZMod (2 ^ d) => (a, b)) ⁻¹' {(a, ((j : ℕ) : ZMod (2 ^ d)))} = {((j : ℕ) : ZMod (2 ^ d))} := by
    ext; simp
  rw [hpre, PMF.toOuterMeasure_apply_singleton]
  change ((floorLaw (2 ^ d * α) (2 ^ d * ((a ⬝ᵥ s).val / q))).map (fun b : ℤ => (b : ZMod (2 ^ d))))
    ((j : ℕ) : ZMod (2 ^ d)) = _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ← PMF.toMeasure_apply_eq_toOuterMeasure]
  unfold floorLaw
  rw [Measure.toPMF_toMeasure, Measure.map_apply (w5_meas _) MeasurableSet.of_discrete, w5_gauss,
    Measure.map_apply (measurable_const_mul _) (w5_meas _ MeasurableSet.of_discrete)]
  unfold ReaderLat3B.noiseMeasure realGaussian
  congr 1
  ext e
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
  rw [← w5_floor_mod d _ _ j.isLt, mul_add]

theorem lweAt_B {k m q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) :
    lweTorusAt m q d α s (toSamplesB inst) = ReaderLat3B.lweInstWeight k m q d α s inst := by
  unfold lweTorusAt ReaderLat3B.lweInstWeight
  have hinj : Function.Injective (fun z : Fin m → (Fin k → ZMod q) × ZMod (2 ^ d) =>
      ((Matrix.of fun i => (z i).1 : Matrix (Fin m) (Fin k) (ZMod q)), fun i => (z i).2)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    funext i
    exact Prod.ext (congrFun h.1 i) (congrFun h.2 i)
  refine (w5_map_inj _ hinj _ (fun i => ((inst i).1, (((inst i).2 : ℕ) : ZMod (2 ^ d))))).trans ?_
  rw [w5_iid_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact w5_sample α s (inst i).1 (inst i).2

theorem unif_B {k m q d : ℕ} [NeZero q] (inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d)) :
    (uniformLaw (Samples (ZMod q) (ZMod (2 ^ d)) m k)) (toSamplesB inst) = ReaderLat3B.unifInstWeight k m q d inst := by
  rw [PMF.uniformOfFintype_apply]
  unfold ReaderLat3B.unifInstWeight
  have hc : (Fintype.card (Samples (ZMod q) (ZMod (2 ^ d)) m k) : ℝ≥0∞) = ((q : ℝ≥0∞) ^ k) ^ m * (2 ^ d) ^ m := by
    have hM : Fintype.card (Matrix (Fin m) (Fin k) (ZMod q)) = Fintype.card (Fin m → Fin k → ZMod q) :=
      Fintype.card_congr (Equiv.refl _)
    rw [Fintype.card_prod, hM]
    simp [ZMod.card]
  rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow, ENNReal.inv_pow,
    ENNReal.mul_inv (a := (q : ℝ≥0∞) ^ k) (b := 2 ^ d) (Or.inr (by simp)) (Or.inr (by simp))]

theorem w5_unif_secret {k q : ℕ} [NeZero q] (s : Fin k → ZMod q) :
    (uniformLaw (Fin k → ZMod q)) s = ((q : ℝ≥0∞) ^ k)⁻¹ := by
  rw [PMF.uniformOfFintype_apply]
  simp [ZMod.card]

/-- The frozen success of a solver (`RandomFunction.finds`, as in the frozen `AttacksLWE`) is reader B's. -/
theorem finds_B {k m q d : ℕ} [NeZero q] (α : ℝ)
    (W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ d)) m k) fun _ => Fin k → ZMod q) :
    ENNReal.ofReal (W.finds (uniformLaw _) (lweTorusAt m q d α)) =
      solverSuccessB k m q d α (fun inst s => W (toSamplesB inst) (some s)) := by
  unfold RandomFunction.finds PMF.prob
  rw [ENNReal.ofReal_toReal (by rw [PMF.toOuterMeasure_apply]; exact PMF.tsum_coe_indicator_ne_top _ _),
    PMF.toOuterMeasure_bind_apply, tsum_fintype]
  unfold solverSuccessB
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [w5_unif_secret, PMF.toOuterMeasure_map_apply]
  have hpre : (fun y : Option (Fin k → ZMod q) => (s, y)) ⁻¹' {z | z.2 = some z.1} = {some s} := by
    ext y; simp
  rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, ← w5Equiv.tsum_eq, tsum_fintype]
  simp only [w5Equiv_apply, lweAt_B]

theorem w5_bind_true {k m q d : ℕ} [NeZero q] (ν : PMF (Samples (ZMod q) (ZMod (2 ^ d)) m k))
    (T : Samples (ZMod q) (ZMod (2 ^ d)) m k → PMF Bool) :
    (ν.bind T) true = ∑ inst : Fin m → (Fin k → ZMod q) × Fin (2 ^ d), ν (toSamplesB inst) * T (toSamplesB inst) true := by
  rw [PMF.bind_apply, ← w5Equiv.tsum_eq, tsum_fintype]
  rfl

/-- The frozen advantage of a test (as in the frozen `AttacksLWE`) is reader B's. -/
theorem advLWE_B {k m q d : ℕ} [NeZero q] (α : ℝ) (T : Samples (ZMod q) (ZMod (2 ^ d)) m k → PMF Bool) :
    Cryptography.testAdvantage T (lweTorus k m q d α) (uniformLaw _) =
      |accLWEB k m q d α (fun inst => T (toSamplesB inst) true) - accUnifB k m q d (fun inst => T (toSamplesB inst) true)| := by
  unfold Cryptography.testAdvantage Cryptography.signedAdvantage Cryptography.acceptProbability PMF.prob
    lweTorus accLWEB accUnifB
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton, PMF.bind_bind, PMF.bind_apply,
    tsum_fintype, w5_bind_true]
  simp only [w5_unif_secret, w5_bind_true, lweAt_B, unif_B]

end Bridge3

#print axioms Bridge3.lweAt_B
#print axioms Bridge3.unif_B
#print axioms Bridge3.finds_B
#print axioms Bridge3.advLWE_B
