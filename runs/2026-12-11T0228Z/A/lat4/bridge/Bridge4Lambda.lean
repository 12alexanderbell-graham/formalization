import Closure.Bridge4Defs

/-! # A5 paper 4 bridges: the first minimum and the parameters (writer W1, run 2026-12-11T0228Z)

`successiveMinimum L 1` is the least norm of a nonzero vector of `L` (as an infimum), and the frozen parameters
`Nat.clog 2`, `largestExponent`, `noiseRate` are the readers' `⌈log₂ n⌉`, `k`, `α`. -/

open QL QL.Common QL.Euclid QL.P04

namespace Bridge4

/-! ## Helpers -/

/-- Two sets of reals with the same lower bounds from below: `S` is contained in the upper closure of `R`, `R ⊆ S`,
and `R` is nonnegative. Then their infima agree (also when `R` is empty: both are `0`). -/
lemma sInf_eq_of_upper {S R : Set ℝ} (hR0 : ∀ r ∈ R, 0 ≤ r)
    (h1 : ∀ l ∈ S, ∃ r ∈ R, r ≤ l) (h2 : ∀ r ∈ R, r ∈ S) : sInf S = sInf R := by
  rcases R.eq_empty_or_nonempty with hR | hR
  · have hS : S = ∅ := by
      ext l
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hl
      obtain ⟨r, hr, -⟩ := h1 l hl
      rw [hR] at hr
      exact hr
    rw [hS, hR]
  · have hRb : BddBelow R := ⟨0, hR0⟩
    have hSb : BddBelow S := ⟨0, fun l hl => by
      obtain ⟨r, hr, hrl⟩ := h1 l hl
      exact (hR0 r hr).trans hrl⟩
    apply le_antisymm
    · exact csInf_le_csInf hSb hR h2
    · apply le_csInf ⟨_, h2 _ hR.some_mem⟩
      intro l hl
      obtain ⟨r, hr, hrl⟩ := h1 l hl
      exact (csInf_le hRb hr).trans hrl

/-- `λ₁` is the infimum of the norms of the nonzero lattice vectors. -/
lemma successiveMinimum_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) : successiveMinimum L 1 = sInf {a : ℝ | ∃ x ∈ L, x ≠ 0 ∧ a = ‖x‖} := by
  unfold successiveMinimum
  have hS : ∀ l : ℝ, 1 ≤ Module.finrank ℝ (Submodule.span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l}) ↔
      ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ l := by
    intro l
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
    constructor
    · intro h
      by_contra h'
      apply h
      rintro x ⟨hx, hl⟩
      by_contra h0
      exact h' ⟨x, hx, h0, hl⟩
    · rintro ⟨x, hx, h0, hl⟩ h
      exact h0 (h x ⟨hx, hl⟩)
  apply sInf_eq_of_upper
  · rintro r ⟨x, -, -, rfl⟩
    exact norm_nonneg x
  · intro l hl
    obtain ⟨x, hx, h0, hle⟩ := (hS l).1 hl
    exact ⟨‖x‖, ⟨x, hx, h0, rfl⟩, hle⟩
  · rintro a ⟨x, hx, h0, rfl⟩
    exact (hS _).2 ⟨x, hx, h0, le_rfl⟩

lemma toSpace_apply {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : (toSpace v : EuclideanSpace ℝ (Fin n)) i = (v i : ℝ) := by
  rfl

lemma norm_toSpace {n : ℕ} (v : Fin n → ℚ) : ‖(toSpace v : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (∑ i, ((v i : ℚ) : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toSpace_apply, Real.norm_eq_abs, sq_abs]

lemma toSpace_eq_zero {n : ℕ} (v : Fin n → ℚ) : (toSpace v : EuclideanSpace ℝ (Fin n)) = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
    simpa [toSpace_apply] using this
  · rintro rfl
    exact map_zero _

/-- The lattice vector with the integer coordinates `z` in the columns of `B`. -/
def colVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) : Fin n → ℚ := fun i => ∑ j, (z j : ℚ) * B i j

lemma mem_latticeOf {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ latticeOf B ↔ ∃ z : Fin n → ℤ, toSpace (colVec B z) = x := by
  unfold latticeOf spannedLattice
  rw [Submodule.mem_span_range_iff_exists_fun]
  have : ∀ z : Fin n → ℤ, ∑ j, z j • toSpace (B.col j) = toSpace (colVec B z) := by
    intro z
    have h : (∑ j, z j • toSpace (B.col j) : EuclideanSpace ℝ (Fin n)) = toSpace (∑ j, z j • B.col j) := by
      rw [map_sum]
      simp only [map_zsmul]
    rw [h]
    congr 1
    funext i
    simp [colVec, Finset.sum_apply, Matrix.col, zsmul_eq_mul]
  simp only [this]

lemma lambda1_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    successiveMinimum (latticeOf B) 1 =
      sInf {a : ℝ | ∃ z : Fin n → ℤ, colVec B z ≠ 0 ∧ a = Real.sqrt (∑ i, ((colVec B z i : ℚ) : ℝ) ^ 2)} := by
  rw [successiveMinimum_one]
  congr 1
  ext a
  constructor
  · rintro ⟨x, hx, h0, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_latticeOf B x).1 hx
    exact ⟨z, fun h => h0 ((toSpace_eq_zero _).2 h), norm_toSpace _⟩
  · rintro ⟨z, h0, rfl⟩
    exact ⟨toSpace (colVec B z), (mem_latticeOf B _).2 ⟨z, rfl⟩, fun h => h0 ((toSpace_eq_zero _).1 h),
      (norm_toSpace _).symm⟩

/-! ## 1. The first minimum -/

theorem lambda1_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    successiveMinimum (latticeOf B) 1 = ReaderLat4A.lambda1 (fun i j => B j i) := by
  rw [lambda1_eq]
  rfl

theorem lambda1_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    successiveMinimum (latticeOf B) 1 = ReaderLat4B.lam1 B := by
  rw [lambda1_eq]
  unfold ReaderLat4B.lam1 ReaderLat4B.latticeSet ReaderLat4B.normR
  have hv : ∀ z : Fin n → ℤ, colVec B z = B.mulVec (fun i => ((z i : ℤ) : ℚ)) := by
    intro z
    funext i
    simp [colVec, Matrix.mulVec, dotProduct, mul_comm]
  congr 1
  ext a
  constructor
  · rintro ⟨z, h0, rfl⟩
    exact ⟨colVec B z, ⟨z, hv z⟩, h0, rfl⟩
  · rintro ⟨v, ⟨z, rfl⟩, h0, rfl⟩
    exact ⟨z, by rwa [hv], by rw [hv]⟩

/-! ## 5. Parameters -/

theorem clog_A (n : ℕ) : Nat.clog 2 n = ReaderLat4A.ceilLog2 n := by
  unfold ReaderLat4A.ceilLog2
  have := Real.natCeil_logb_natCast 2 n
  push_cast at this
  exact this.symm

lemma two_le_clog {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.clog 2 n := by
  by_contra h
  have h1 : Nat.clog 2 n ≤ 1 := by omega
  rw [Nat.clog_le_iff_le_pow (by norm_num)] at h1
  omega

lemma clog_le_one {n : ℕ} (hn : n ≤ 2) : Nat.clog 2 n ≤ 1 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  omega

theorem largestExponent_A (c₀ n : ℕ) (hc₀ : 1 ≤ c₀) : largestExponent c₀ n = ReaderLat4A.kOf c₀ n := by
  unfold largestExponent ReaderLat4A.kOf
  rw [← clog_A]
  rcases le_or_gt 3 n with hn | hn
  · have hb : 1 < Nat.clog 2 n := two_le_clog hn
    have hN : n ^ c₀ ≠ 0 := pow_ne_zero _ (by omega)
    have hset : {k : ℕ | Nat.clog 2 n ^ k ≤ n ^ c₀} = Set.Iic (Nat.log (Nat.clog 2 n) (n ^ c₀)) := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_Iic]
      exact (Nat.le_log_iff_pow_le hb hN).symm
    rw [hset, csSup_Iic]
  · have hb : Nat.clog 2 n ≤ 1 := clog_le_one (by omega)
    rw [Nat.log_of_left_le_one hb, eq_comm]
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨M, hM⟩
    have hmem : M + 1 ∈ {k : ℕ | Nat.clog 2 n ^ k ≤ n ^ c₀} := by
      simp only [Set.mem_setOf_eq]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp [Nat.clog_of_right_le_one, zero_pow (by omega : c₀ ≠ 0)]
      · calc Nat.clog 2 n ^ (M + 1) ≤ 1 := pow_le_one₀ (Nat.zero_le _) hb
          _ ≤ n ^ c₀ := Nat.one_le_pow _ _ h0
    have := hM hmem
    omega

theorem largestExponent_B (c₀ n : ℕ) (hn : 3 ≤ n) : largestExponent c₀ n = ReaderLat4B.kmax c₀ n := by
  unfold largestExponent ReaderLat4B.kmax
  have hb : 1 < Nat.clog 2 n := two_le_clog hn
  have hN : n ^ c₀ ≠ 0 := pow_ne_zero _ (by omega)
  symm
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => Nat.pow_log_le_self _ hN, ?_⟩
  · exact (Nat.lt_pow_self (n := Nat.log (Nat.clog 2 n) (n ^ c₀)) hb).le.trans (Nat.pow_log_le_self _ hN)
  · intro k hk _ hk'
    have := Nat.le_log_of_pow_le hb hk'
    omega

theorem sampleCount_A (k n : ℕ) : sampleCount k n = ReaderLat4A.cor14m k n := rfl

theorem noiseRate_A (k n : ℕ) : noiseRate k n = ReaderLat4A.cor14alpha k n := by
  unfold noiseRate ReaderLat4A.cor14alpha
  rw [← clog_A, sampleCount_A]

theorem noiseRate_B (k n : ℕ) : noiseRate k n = ReaderLat4B.regevAlpha n k := rfl

end Bridge4

#print axioms Bridge4.lambda1_A
#print axioms Bridge4.lambda1_B
#print axioms Bridge4.clog_A
#print axioms Bridge4.largestExponent_A
#print axioms Bridge4.largestExponent_B
#print axioms Bridge4.sampleCount_A
#print axioms Bridge4.noiseRate_A
#print axioms Bridge4.noiseRate_B
