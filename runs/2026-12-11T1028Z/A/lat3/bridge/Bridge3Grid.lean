import Closure.Bridge3Defs

/-! # A5 paper 3 bridges, writer W2: Gaussian noise modulo the lattice and the advantage at width `τ` -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3

/-! ## Helpers -/

/-- The entrywise cast `ℚ → ℝ` commutes with the (nonsingular) inverse, also when `det B = 0`. -/
theorem grid_inv_map {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    (B⁻¹.map (↑) : Matrix (Fin n) (Fin n) ℝ) = (ReaderLat3B.ratMatR B)⁻¹ := by
  have h1 := (Rat.castHom ℝ).map_adjugate B
  have h2 := (Rat.castHom ℝ).map_det B
  simp only [RingHom.mapMatrix_apply] at h1 h2
  rw [Matrix.inv_def, Matrix.inv_def, ReaderLat3B.ratMatR]
  have h1' : (B.map fun q : ℚ => (q : ℝ)).adjugate = B.adjugate.map fun q : ℚ => (q : ℝ) := h1.symm
  have h2' : (B.map fun q : ℚ => (q : ℝ)).det = ((B.det : ℚ) : ℝ) := h2.symm
  rw [h1', h2']
  ext i j
  simp [Matrix.map_apply, Matrix.smul_apply, Ring.inverse_eq_inv']

/-- Lebesgue integral of a product of one-variable functions against a product measure. -/
theorem grid_lintegral_pi {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) (fun x => ∏ i, f i (x i))]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have hm : Measurable fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i) :=
      Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply _)
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf _)]

/-- Reader A's density is the product of the Gaussian densities of variance `τ²/(2π)`. -/
theorem grid_density (n : ℕ) (τ : ℝ) (hτ : 0 < τ) (x : Fin n → ℝ) :
    ENNReal.ofReal ((τ ^ n)⁻¹ * Real.exp (-Real.pi * (∑ i, x i ^ 2) / τ ^ 2)) =
      ∏ i, ProbabilityTheory.gaussianPDF 0 (τ ^ 2 / (2 * Real.pi)).toNNReal (x i) := by
  simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  have hv : ((τ ^ 2 / (2 * Real.pi)).toNNReal : ℝ) = τ ^ 2 / (2 * Real.pi) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hv]
  have h0 : 2 * Real.pi * (τ ^ 2 / (2 * Real.pi)) = τ ^ 2 := by field_simp
  have hsum : ∑ i, -(x i - 0) ^ 2 / (2 * (τ ^ 2 / (2 * Real.pi))) =
      -Real.pi * (∑ i, x i ^ 2) / τ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  rw [h0, Real.sqrt_sq hτ.le, Finset.prod_mul_distrib, ← Real.exp_sum, hsum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_pow]

/-- The mass of the frozen `noiseModLattice` at `g`, with reader B's rounding. -/
theorem grid_noise_apply {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ : ℝ) (g : Fin n → ZMod (2 ^ p)) :
    noiseModLattice B p τ g = (Measure.pi fun _ : Fin n => realGaussian τ)
      {z | ∀ i, ReaderLat3B.gridRound p (((ReaderLat3B.ratMatR B)⁻¹ *ᵥ z) i) = g i} := by
  unfold noiseModLattice
  rw [Measure.toPMF_apply, Measure.map_apply _ (measurableSet_singleton g)]
  · congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff, grid_inv_map,
      round_eq, ReaderLat3B.gridRound]
  · refine measurable_pi_iff.mpr fun i => ?_
    simp_rw [round_eq]
    refine Measurable.of_discrete.comp (Measurable.floor ?_)
    simp only [Matrix.mulVec, dotProduct]
    fun_prop

/-- Acceptance probability of a bind over a finite type. -/
theorem grid_acc_bind {X : Type} [Fintype X] (P : PMF X) (f : X → PMF Bool) :
    Cryptography.acceptProbability (P.bind f) =
      ∑ x, (P x).toReal * Cryptography.acceptProbability (f x) := by
  simp only [Cryptography.acceptProbability, PMF.prob, PMF.toOuterMeasure_apply_singleton,
    PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp [ENNReal.toReal_mul]

theorem grid_unif {n p : ℕ} (g : Fin n → ZMod (2 ^ p)) :
    ((uniformLaw (Fin n → ZMod (2 ^ p))) g).toReal = ((2 : ℝ) ^ (n * p))⁻¹ := by
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  simp [ZMod.card]
  rw [← pow_mul, mul_comm]

/-- Reader A's rounding read as an element of `ℤ/2^p`. -/
theorem grid_cast_iff (p : ℕ) (m : ℤ) (a : ℕ) (ha : a < 2 ^ p) :
    ((m : ZMod (2 ^ p)) = ((a : ℕ) : ZMod (2 ^ p))) ↔ (Int.emod m (2 ^ p)).toNat = a := by
  change _ ↔ (m % 2 ^ p).toNat = a
  have hN : (((2 ^ p : ℕ) : ℤ)) = 2 ^ p := by push_cast; ring
  have ha' : (a : ℤ) < 2 ^ p := by exact_mod_cast ha
  rw [← Int.cast_natCast (R := ZMod (2 ^ p)), ZMod.intCast_eq_intCast_iff, Int.ModEq, hN,
    Int.emod_eq_of_lt (by omega) ha']
  have h0 : 0 ≤ m % 2 ^ p := Int.emod_nonneg _ (by positivity)
  generalize m % 2 ^ p = r at *
  omega

/-- `Fin (2^p) ≃ ZMod (2^p)` by the cast of the value. -/
def gridE (p : ℕ) : Fin (2 ^ p) ≃ ZMod (2 ^ p) where
  toFun k := ((k : ℕ) : ZMod (2 ^ p))
  invFun g := ⟨g.val, ZMod.val_lt g⟩
  left_inv k := Fin.ext (ZMod.val_cast_of_lt k.isLt)
  right_inv g := ZMod.natCast_zmod_val g

/-! ## The statements -/

theorem gauss_A (n : ℕ) (τ : ℝ) (hτ : 0 < τ) : ReaderLat3A.nuN n τ = Measure.pi fun _ : Fin n => realGaussian τ := by
  set v : NNReal := (τ ^ 2 / (2 * Real.pi)).toNNReal with hvdef
  have hv : v ≠ 0 := by
    have : 0 < τ ^ 2 / (2 * Real.pi) := by positivity
    rw [hvdef]
    intro h
    rw [Real.toNNReal_eq_zero] at h
    linarith
  have hG : realGaussian τ = volume.withDensity (ProbabilityTheory.gaussianPDF 0 v) := by
    show ProbabilityTheory.gaussianReal 0 v = _
    exact ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv
  have hN : ReaderLat3A.nuN n τ =
      volume.withDensity (fun x => ∏ i, ProbabilityTheory.gaussianPDF 0 v (x i)) := by
    unfold ReaderLat3A.nuN
    congr 1
    funext x
    exact grid_density n τ hτ x
  rw [hN]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    grid_lintegral_pi _ _ (fun i => ProbabilityTheory.measurable_gaussianPDF 0 v)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hG, withDensity_apply _ (hs i)]

theorem gauss_B (n : ℕ) (τ2 : ℝ) (hτ2 : 0 ≤ τ2) :
    ReaderLat3B.nuWidth n τ2 = Measure.pi fun _ : Fin n => realGaussian √τ2 := by
  simp only [ReaderLat3B.nuWidth, realGaussian, Real.sq_sqrt hτ2]

theorem adv_A {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ : ℝ) (hτ : 0 < τ) (f : (Fin n → ZMod (2 ^ p)) → PMF Bool) :
    Cryptography.testAdvantage f (noiseModLattice B p τ) (uniformLaw _) =
      advA n p B τ (fun k => Cryptography.acceptProbability (f fun i => ((k i : ℕ) : ZMod (2 ^ p)))) := by
  let E : (Fin n → Fin (2 ^ p)) ≃ (Fin n → ZMod (2 ^ p)) := Equiv.piCongrRight fun _ => gridE p
  have hE : ∀ k, E k = fun i => ((k i : ℕ) : ZMod (2 ^ p)) := fun k => rfl
  unfold Cryptography.testAdvantage Cryptography.signedAdvantage advA
  congr 1
  rw [grid_acc_bind, grid_acc_bind]
  simp only [grid_unif, ← Finset.mul_sum]
  congr 1
  · symm
    refine Fintype.sum_equiv E _ _ fun k => ?_
    rw [hE, grid_noise_apply, ← gauss_A n τ hτ]
    congr 3
    ext z
    simp only [Set.mem_setOf_eq]
    refine forall_congr' fun i => ?_
    rw [ReaderLat3B.gridRound, ReaderLat3A.gridRound, grid_cast_iff p _ _ (k i).isLt, mul_comm]
    rfl
  · congr 1
    symm
    exact Fintype.sum_equiv E _ _ fun k => by rw [hE]

theorem adv_B {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℝ) (hτ2 : 0 < τ2)
    (f : (Fin n → ZMod (2 ^ p)) → PMF Bool) :
    Cryptography.testAdvantage f (noiseModLattice B p √τ2) (uniformLaw _) =
      advB B p τ2 (fun g => Cryptography.acceptProbability (f g)) := by
  unfold Cryptography.testAdvantage Cryptography.signedAdvantage advB
  congr 1
  rw [grid_acc_bind, grid_acc_bind, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [grid_unif, grid_noise_apply, ← gauss_B n τ2 hτ2.le, ← pow_mul, mul_comm n p]
  ring

end Bridge3

#print axioms Bridge3.gauss_A
#print axioms Bridge3.gauss_B
#print axioms Bridge3.adv_A
#print axioms Bridge3.adv_B
