import Closure.Bridge2Defs

/-! # A5 paper 2 bridges, writer V5: the random lattice `𝒲_n` (Definition 12.2), reader A

Run 2026-12-11T0628Z. Statements `rl_A`, `rlSupp_A` copied verbatim from `Bridge2Iface.lean`. -/

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2

/-- The frozen Hermite form is reader A's HNF. -/
theorem V5_isHermiteForm_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    IsHermiteForm H ↔ ReaderLat2A.IsHNF H :=
  ⟨fun h => ⟨h.upper, h.pos, h.reduced⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem V5_det_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (h : ReaderLat2A.IsHNF H) :
    H.det = ∏ i, H i i :=
  det_of_isUpperTriangular (fun _ _ hij => h.1 _ _ hij)

theorem V5_det_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (h : ReaderLat2A.IsHNF H) : 0 < H.det := by
  rw [V5_det_eq h]
  exact Finset.prod_pos fun i _ => h.2.1 i

theorem V5_diag_le_det {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (h : ReaderLat2A.IsHNF H) (i : Fin n) :
    H i i ≤ H.det := by
  rw [V5_det_eq h, ← Finset.mul_prod_erase Finset.univ (fun j => H j j) (Finset.mem_univ i)]
  have h1 : (1 : ℤ) ≤ ∏ j ∈ Finset.univ.erase i, H j j := by
    have := Finset.prod_pos (s := Finset.univ.erase i) (f := fun j => H j j) (fun j _ => h.2.1 j)
    omega
  exact le_mul_of_one_le_right (h.2.1 i).le h1

/-- On HNF matrices the frozen weight is reader A's weight. -/
theorem V5_weight_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (h : ReaderLat2A.IsHNF H) :
    latticeWeight n H = ReaderLat2A.Wweight n H := by
  have hd : (0 : ℝ) ≤ (H.det : ℝ) := by exact_mod_cast (V5_det_pos h).le
  unfold latticeWeight ReaderLat2A.Wweight
  rw [if_pos ((V5_isHermiteForm_iff H).2 h), Real.rpow_neg hd, Real.rpow_natCast, inv_pow]
  unfold tent ReaderLat2A.omegaW dilation
  push_cast
  rfl

theorem V5_weight_eq_indicator {n : ℕ} :
    latticeWeight n = {H : Matrix (Fin n) (Fin n) ℤ | ReaderLat2A.IsHNF H}.indicator (ReaderLat2A.Wweight n) := by
  funext H
  by_cases h : ReaderLat2A.IsHNF H
  · rw [Set.indicator_of_mem (show H ∈ {H | ReaderLat2A.IsHNF H} from h), V5_weight_eq h]
  · rw [Set.indicator_of_notMem (show H ∉ {H | ReaderLat2A.IsHNF H} from h)]
    unfold latticeWeight
    rw [if_neg (fun h' => h ((V5_isHermiteForm_iff H).1 h'))]

/-- The support of the frozen weight lies in a bounded box. -/
theorem V5_support_sub {n : ℕ} :
    Function.support (latticeWeight n) ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
        (fun _ : Fin n => Set.Icc (0 : ℤ) (2 * ((2 : ℤ) ^ (14 * n)) ^ n))) := by
  intro H hH
  have hH' : latticeWeight n H ≠ 0 := hH
  have hhf : IsHermiteForm H := by
    by_contra hc
    exact hH' (by unfold latticeWeight; rw [if_neg hc])
  have h := (V5_isHermiteForm_iff H).1 hhf
  have hdpos : (0 : ℝ) < (H.det : ℝ) := by exact_mod_cast V5_det_pos h
  -- the tent is positive
  have htent : 0 < tent ((H.det : ℝ) / (dilation n : ℝ) ^ n) := by
    unfold latticeWeight at hH'
    rw [if_pos hhf] at hH'
    have hpos := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hH')
    have hinv : 0 < ((H.det : ℝ)⁻¹) ^ n := pow_pos (inv_pos.2 hdpos) n
    by_contra hc
    push_neg at hc
    have : (H.det : ℝ)⁻¹ ^ n * tent ((H.det : ℝ) / (dilation n : ℝ) ^ n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hinv.le hc
    have hh : (H.det : ℝ)⁻¹ ^ n * tent ((H.det : ℝ) / (dilation n : ℝ) ^ n) =
        (H.det : ℝ)⁻¹ ^ n * tent (H.det / dilation n ^ n) := rfl
    linarith
  have hSpos : (0 : ℝ) < (dilation n : ℝ) ^ n := by
    unfold dilation; positivity
  have hlog : Real.logb 2 ((H.det : ℝ) / (dilation n : ℝ) ^ n) < 1 := by
    unfold tent at htent
    have := lt_max_iff.1 htent
    rcases this with h0 | h1
    · exact absurd h0 (lt_irrefl 0)
    · have := le_abs_self (Real.logb 2 ((H.det : ℝ) / (dilation n : ℝ) ^ n))
      linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos hdpos hSpos), Real.rpow_one,
    div_lt_iff₀ hSpos] at hlog
  have hdetZ : H.det < 2 * ((2 : ℤ) ^ (14 * n)) ^ n := by
    unfold dilation at hlog
    push_cast at hlog
    exact_mod_cast hlog
  intro i _ j _
  constructor
  · rcases lt_trichotomy i j with hij | hij | hij
    · exact (h.2.2 i j hij).1
    · subst hij; exact (h.2.1 i).le
    · exact (h.1 i j hij).ge
  · rcases lt_trichotomy i j with hij | hij | hij
    · have := (h.2.2 i j hij).2
      have := V5_diag_le_det h i
      omega
    · subst hij
      have := V5_diag_le_det h i
      omega
    · rw [h.1 i j hij]
      have : (0 : ℤ) < 2 * ((2 : ℤ) ^ (14 * n)) ^ n := by positivity
      omega

theorem V5_support_finite {n : ℕ} : (Function.support (latticeWeight n)).Finite :=
  (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset V5_support_sub

theorem V5_tsum_ne_top {n : ℕ} : ∑' H, latticeWeight n H ≠ ⊤ := by
  rw [tsum_eq_sum (s := V5_support_finite.toFinset) (fun b hb => by
    simpa [Set.Finite.mem_toFinset] using hb)]
  exact ENNReal.sum_ne_top.2 fun _ _ => by unfold latticeWeight; split_ifs <;> simp

/-- A matrix of positive weight: `diag(S^n, 1, …, 1)` (the identity for `n = 0`). -/
theorem V5_exists_pos (n : ℕ) : ∃ H, latticeWeight n H ≠ 0 := by
  have hc' : (0 : ℤ) < ((2 : ℤ) ^ (14 * n)) ^ n := by positivity
  let d : Fin n → ℤ := fun i => if i.val = 0 then ((2 : ℤ) ^ (14 * n)) ^ n else 1
  have hdpos : ∀ i, 0 < d i := fun i => by
    simp only [d]; split_ifs <;> omega
  have hdet : (Matrix.diagonal d).det = ((2 : ℤ) ^ (14 * n)) ^ n := by
    rw [det_diagonal]
    cases n with
    | zero => simp
    | succ m =>
      rw [Fin.prod_univ_succ]
      simp [d]
  have hH : ReaderLat2A.IsHNF (Matrix.diagonal d) := by
    refine ⟨fun i j hij => diagonal_apply_ne _ (ne_of_gt hij), fun i => ?_, fun i j hij => ?_⟩
    · rw [diagonal_apply_eq]; exact hdpos i
    · rw [diagonal_apply_ne _ (ne_of_lt hij), diagonal_apply_eq]; exact ⟨le_refl _, hdpos i⟩
  refine ⟨Matrix.diagonal d, ?_⟩
  unfold latticeWeight
  rw [if_pos ((V5_isHermiteForm_iff _).2 hH), hdet]
  have hS : (((((2 : ℤ) ^ (14 * n)) ^ n : ℤ)) : ℝ) / (dilation n : ℝ) ^ n = 1 := by
    unfold dilation; push_cast
    exact div_self (by positivity)
  have ht : tent (((((2 : ℤ) ^ (14 * n)) ^ n : ℤ)) / (dilation n : ℝ) ^ n) = 1 := by
    rw [hS]; unfold tent; simp
  rw [show tent ((((((2 : ℤ) ^ (14 * n)) ^ n : ℤ)) : ℝ) / ((dilation n : ℕ) : ℝ) ^ n) = 1 from ht]
  simp only [mul_one, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

theorem V5_tsum_ne_zero {n : ℕ} : ∑' H, latticeWeight n H ≠ 0 := by
  obtain ⟨H, hH⟩ := V5_exists_pos n
  exact fun h => hH (ENNReal.tsum_eq_zero.1 h H)

theorem V5_tsum_eq {n : ℕ} :
    ∑' H, latticeWeight n H =
      ∑' H' : {H' : Matrix (Fin n) (Fin n) ℤ // ReaderLat2A.IsHNF H'}, ReaderLat2A.Wweight n H'.1 := by
  rw [V5_weight_eq_indicator]
  exact (tsum_subtype {H : Matrix (Fin n) (Fin n) ℤ | ReaderLat2A.IsHNF H} (ReaderLat2A.Wweight n)).symm

theorem V5_weighted_eq {n : ℕ} :
    PMF.weighted (latticeWeight n) 1 = PMF.normalize (latticeWeight n) V5_tsum_ne_zero V5_tsum_ne_top := by
  unfold PMF.weighted
  rw [dif_pos ⟨V5_tsum_ne_zero, V5_tsum_ne_top⟩]

theorem V5_cast_injective {n : ℕ} :
    Function.Injective fun H : Matrix (Fin n) (Fin n) ℤ => H.map (fun z => (z : ℚ)) := by
  intro A B h
  ext i j
  have := congrFun (congrFun h i) j
  simpa using this

theorem rl_A {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hH : ReaderLat2A.IsHNF H) :
    randomLattice n (H.map (↑)) =
      ReaderLat2A.Wweight n H / ∑' H' : {H' : Matrix (Fin n) (Fin n) ℤ // ReaderLat2A.IsHNF H'}, ReaderLat2A.Wweight n H'.1 := by
  unfold randomLattice
  rw [V5_weighted_eq, PMF.map_apply, tsum_eq_single H, if_pos rfl, PMF.normalize_apply, V5_weight_eq hH,
    V5_tsum_eq, div_eq_mul_inv]
  intro H' hne
  rw [if_neg]
  intro heq
  exact hne (V5_cast_injective heq.symm)

theorem rlSupp_A {n : ℕ} (B : RatMatrix n n) (hB : randomLattice n B ≠ 0) :
    ∃ H, ReaderLat2A.IsHNF H ∧ B = ReaderLat2A.hnfQ H := by
  have hmem : B ∈ (randomLattice n).support := (PMF.mem_support_iff _ _).2 hB
  unfold randomLattice at hmem
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hmem
  rw [PMF.mem_support_iff, V5_weighted_eq, PMF.normalize_apply] at ha
  have hw : latticeWeight n a ≠ 0 := fun h => ha (by rw [h, zero_mul])
  have hhf : IsHermiteForm a := by
    by_contra hc
    exact hw (by unfold latticeWeight; rw [if_neg hc])
  exact ⟨a, (V5_isHermiteForm_iff a).1 hhf, rfl⟩

end Bridge2

#print axioms Bridge2.rl_A
#print axioms Bridge2.rlSupp_A
