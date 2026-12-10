import OAI.InformationTheory.PhotonNumber.Inequality

/-!
# O141 (`epni`), run 2026-12-10T0428Z: product thermal states for every `r ≥ 0`

OpenAI's library defines `thermalState n r (hr : 0 < r)` and proves `thermal_beamOutput` only for
strictly positive mean photon numbers. The readers' thermal states include the vacuum (`r = 0`).
Here `thS n r (hr : 0 ≤ r)` is the same diagonal state for `r ≥ 0` (equal by `rfl` to the
library's for `r > 0`), with its matrix entries, energy `n r`, entropy `n g(r)` (vacuum handled
directly), operator-norm continuity in `r` (`TraceEnsemble.tendsto_operator`), and
`thermal_out`: `beamOutput η (τ_a) (τ_b) = τ_{ηa+(1-η)b}` for all `a, b ≥ 0`, obtained from the
library's `a, b > 0` case at `a + ε, b + ε` and the library's `tendsto_beamOutput`.
-/

namespace EpniThermalLib

open OAI OAI.EntropyPhotonNumber Filter Topology

noncomputable section

variable {n : ℕ}

theorem thW_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : NumberIndex n) :
    0 ≤ QuantumTrace.thermalWeight n r k := by
  unfold QuantumTrace.thermalWeight
  exact Finset.prod_nonneg fun j _ => by positivity

theorem thW_zero (n : ℕ) (k : NumberIndex n) :
    QuantumTrace.thermalWeight n 0 k = if k = 0 then 1 else 0 := by
  unfold QuantumTrace.thermalWeight
  simp only [zero_add, inv_one, one_mul, zero_div]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)

theorem hasSum_thW (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (QuantumTrace.thermalWeight n r) 1 := by
  rcases hr.lt_or_eq with h | h
  · exact QuantumTrace.hasSum_thermalWeight n h
  · subst h
    have : QuantumTrace.thermalWeight n 0 = fun k => if k = 0 then (1 : ℝ) else 0 :=
      funext (thW_zero n)
    rw [this]
    exact hasSum_ite_eq 0 1

/-- The product thermal state for every `r ≥ 0` (the vacuum at `r = 0`); for `r > 0` it is
the library's `thermalState` (by `rfl`). -/
def thS (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : State n :=
  diagonalState (QuantumTrace.thermalWeight n r) (thW_nonneg n hr) (hasSum_thW n hr)

theorem thermalState_eq (n : ℕ) {r : ℝ} (hr : 0 < r) : thermalState n r hr = thS n r hr.le := rfl

theorem thS_congr (n : ℕ) {r r' : ℝ} (h : r = r') (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    thS n r hr = thS n r' hr' := by subst h; rfl

theorem entry_thS (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (k l : NumberIndex n) :
    entry (thS n r hr).op k l = if k = l then (QuantumTrace.thermalWeight n r k : ℂ) else 0 := by
  rw [entry, ← numberBasis_apply n k, ← numberBasis_apply n l]
  change inner ℂ (numberBasis n k) ((diagonalState _ _ _).op (numberBasis n l)) = _
  rw [diagonalState_eigen, inner_smul_right,
    orthonormal_iff_ite.mp (numberBasis n).orthonormal k l]
  split_ifs with h
  · subst l; simp only [mul_one]
  · simp only [mul_zero]

theorem diag_thS (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : NumberIndex n) :
    (entry (thS n r hr).op k k).re = QuantumTrace.thermalWeight n r k := by
  rw [entry_thS]; simp

theorem thS_finiteEnergy (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : FiniteEnergy (thS n r hr) := by
  rcases hr.lt_or_eq with h | h
  · exact thermalState_finiteEnergy n r h
  · subst h
    unfold FiniteEnergy
    have : (fun k : NumberIndex n => (totalNumber k : ℝ) * (entry (thS n 0 le_rfl).op k k).re)
        = fun _ => 0 := by
      funext k
      rw [diag_thS, thW_zero]
      split_ifs with hk
      · subst hk; simp [totalNumber]
      · simp
    rw [this]; exact summable_zero

theorem thS_energy (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : energy (thS n r hr) = n * r := by
  rcases hr.lt_or_eq with h | h
  · exact thermalState_energy n r h
  · subst h
    unfold energy
    have : (fun k : NumberIndex n => (totalNumber k : ℝ) * (entry (thS n 0 le_rfl).op k k).re)
        = fun _ => 0 := by
      funext k
      rw [diag_thS, thW_zero]
      split_ifs with hk
      · subst hk; simp [totalNumber]
      · simp
    rw [this]; simp

theorem thS_entropy (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : entropy (thS n r hr) = n * g r := by
  rcases hr.lt_or_eq with h | h
  · exact thermalState_entropy n r h
  · subst h
    rw [thS, diagonalState_entropy]
    have : (fun k : NumberIndex n => Real.negMulLog (QuantumTrace.thermalWeight n 0 k))
        = fun _ => 0 := by
      funext k
      rw [thW_zero]
      split_ifs <;> simp
    rw [this]; simp [g]

/-- The `cfc` diagonal of a diagonal state is `negMulLog` of its weights. -/
theorem diag_cfc_diagonalState (p : NumberIndex n → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1)
    (k : NumberIndex n) :
    (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) (diagonalState p hp hs).op) k k).re
      = Real.negMulLog (p k) := by
  rw [← QuantumTrace.entropyOperator_eq_complex (diagonalState p hp hs).positive.isSymmetric,
    entry, ← numberBasis_apply n k,
    QuantumTrace.entropyOperator_apply_eigenvector (diagonalState p hp hs).positive.isSymmetric
      (diagonalState_eigen p hp hs k), inner_smul_right,
    orthonormal_iff_ite.mp (numberBasis n).orthonormal k k, if_pos rfl, mul_one, Complex.ofReal_re]

theorem thS_negMulLog_summable (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Summable fun k : NumberIndex n => Real.negMulLog (QuantumTrace.thermalWeight n r k) := by
  have h := entropy_summable (thS n r hr) (thS_finiteEnergy n hr)
  refine h.congr fun k => ?_
  exact diag_cfc_diagonalState _ _ _ k

theorem thS_entropy_tsum (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∑' k : NumberIndex n, Real.negMulLog (QuantumTrace.thermalWeight n r k) = n * g r := by
  rw [← thS_entropy n hr, thS, diagonalState_entropy]

/-! ## Continuity in the mean photon number and the thermal output for `r ≥ 0` -/

theorem thW_continuousAt (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : NumberIndex n) :
    ContinuousAt (fun x => QuantumTrace.thermalWeight n x k) r := by
  unfold QuantumTrace.thermalWeight
  have h1 : (r + 1) ≠ 0 := by linarith
  fun_prop (disch := exact h1)

def eps (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity

theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_thS (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun m => (thS n (r + eps m) (by linarith [eps_pos m])).op) atTop
      (𝓝 (thS n r hr).op) := by
  have hlim : Tendsto (fun m => r + eps m) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add eps_lim
  apply TraceEnsemble.tendsto_operator (s := 1)
  · intro m
    have hm : 0 ≤ r + eps m := by linarith [eps_pos m]
    convert hasSum_thW n hm using 1
    funext k
    exact TraceEnsemble.diagonalVector_norm_sq _ _ (thW_nonneg n hm) k
  · convert hasSum_thW n hr using 1
    funext k
    exact TraceEnsemble.diagonalVector_norm_sq _ _ (thW_nonneg n hr) k
  · intro k
    unfold TraceEnsemble.diagonalVector
    have hc := ((thW_continuousAt n hr k).tendsto.comp hlim)
    have hs := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp hc)
    exact hs.smul_const _

theorem thermal_out (n : ℕ) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    beamOutput η hη (thS n a ha) (thS n b hb) =
      thS n (η * a + (1 - η) * b)
        (add_nonneg (mul_nonneg hη.1 ha) (mul_nonneg (sub_nonneg.mpr hη.2) hb)) := by
  have hc : 0 ≤ η * a + (1 - η) * b :=
    add_nonneg (mul_nonneg hη.1 ha) (mul_nonneg (sub_nonneg.mpr hη.2) hb)
  apply state_ext
  have hL := tendsto_beamOutput η hη (tendsto_thS n ha) (tendsto_thS n hb)
  have hR := tendsto_thS n hc
  have heq : ∀ m : ℕ, (beamOutput η hη (thS n (a + eps m) (by linarith [eps_pos m]))
      (thS n (b + eps m) (by linarith [eps_pos m]))).op =
      (thS n (η * a + (1 - η) * b + eps m) (by linarith [eps_pos m])).op := by
    intro m
    have ha' : 0 < a + eps m := by linarith [eps_pos m]
    have hb' : 0 < b + eps m := by linarith [eps_pos m]
    have hc' : 0 < η * (a + eps m) + (1 - η) * (b + eps m) := by nlinarith [eps_pos m, hη.1, hη.2]
    have := thermal_beamOutput (n := n) η (a + eps m) (b + eps m) hη ha' hb' hc'
    rw [thermalState_eq, thermalState_eq, thermalState_eq] at this
    rw [this, thS_congr n (by ring : η * (a + eps m) + (1 - η) * (b + eps m) =
      η * a + (1 - η) * b + eps m)]
  simp only [heq] at hL
  exact tendsto_nhds_unique hL hR

end

end EpniThermalLib

#print axioms EpniThermalLib.thS_entropy
#print axioms EpniThermalLib.thS_energy
#print axioms EpniThermalLib.thermal_out
