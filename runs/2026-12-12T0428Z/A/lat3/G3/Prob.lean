import G3.Defs

/-! # Q: reader G's failure probability in reader A's sum form (run 2026-12-12T0428Z). Statement fixed.

Reader G's `failProb` sums over the matrix `A` (uniform), over `z ∼ κ A`, and takes the product-Gaussian measure of the
set of error vectors on which `f` misses. Run 2026-12-11T1028Z's `Bridge3.failA` (reader A's form) sums over the
columns `a`, over the truncated integers `j : Fin N → Fin (2^d)` with the product of the one-dimensional measures
`ReaderLat3A.nu1 α {e | ⌊fract (innerModQ (a i) s + e) 2^d⌋₊ = j i}`, then over `z`. Here they are equal for `α > 0`:
`ReaderLat3G.nu α = ReaderLat3A.nu1 α` (both are the density `α⁻¹ exp(-π x²/α²)`), `bVal d A s e i = j_i / 2^d`
(`fract` of `(Σ a s)/q + e` equals `fract` of `((Σ a s) mod q)/q + e`), and the set of error vectors splits into the
boxes `{e | ∀ i, ⌊…⌋₊ = j i}` (`Measure.pi_pi`). -/

namespace G3

open QL QL.Common QL.P03 MeasureTheory
open scoped ENNReal

/-! ## The reindexing bijection -/

/-- `rowsG` as an equivalence: reader A's columns `a` ↔ reader G's matrix `A`. -/
def q_rowsEquiv (k N q : ℕ) : (Fin N → Fin k → Fin q) ≃ (Fin k → Fin N → Fin q) where
  toFun := rowsG
  invFun := fun A i r => A r i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

@[simp] theorem q_rowsEquiv_apply (k N q : ℕ) (a : Fin N → Fin k → Fin q) :
    q_rowsEquiv k N q a = rowsG a := rfl

/-! ## The noise measure -/

/-- Reader G's Gaussian (Mathlib's `gaussianReal` at variance `α²/(2π)`) is reader A's `ν_α`
(density `α⁻¹ exp(-π x²/α²)`). -/
theorem q_nu_eq (α : ℝ) (hα : 0 < α) : ReaderLat3G.nu α = ReaderLat3A.nu1 α := by
  have h0 : (0:ℝ) ≤ α ^ 2 / (2 * Real.pi) := by positivity
  have hv : (α ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have hπ : 0 < Real.pi := Real.pi_pos
  have hα' : α ≠ 0 := ne_of_gt hα
  unfold ReaderLat3G.nu ReaderLat3A.nu1
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext x
  simp only [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def,
    Real.coe_toNNReal _ h0, sub_zero]
  have h1 : 2 * Real.pi * (α ^ 2 / (2 * Real.pi)) = α ^ 2 := by field_simp
  rw [h1, Real.sqrt_sq hα.le]
  congr 3
  field_simp

/-! ## The truncated sample values -/

theorem q_floor_lt (d : ℕ) (x : ℝ) : ⌊Int.fract x * 2 ^ d⌋₊ < 2 ^ d := by
  have h0 : (0:ℝ) ≤ Int.fract x * 2 ^ d := mul_nonneg (Int.fract_nonneg _) (by positivity)
  rw [Nat.floor_lt h0]
  have h1 : Int.fract x * 2 ^ d < 1 * 2 ^ d :=
    mul_lt_mul_of_pos_right (Int.fract_lt_one x) (by positivity)
  rw [one_mul] at h1
  push_cast
  exact h1

/-- The integer `Σ a s` and its residue mod `q` differ by a multiple of `q`, so the fractional
parts of `(Σ a s)/q + e` and of `((Σ a s) mod q)/q + e` agree. -/
theorem q_fract_eq (q : ℕ) (hq0 : (q : ℝ) ≠ 0) (m : ℕ) (e : ℝ) :
    Int.fract ((m : ℝ) / q + e) = Int.fract (((m % q : ℕ) : ℝ) / q + e) := by
  rw [Int.fract_eq_fract]
  refine ⟨(Nat.cast (m / q) : ℤ), ?_⟩
  have hm : (m : ℝ) = ((m % q : ℕ) : ℝ) + ((m / q : ℕ) : ℝ) * q := by
    rw [show ((m % q : ℕ) : ℝ) + ((m / q : ℕ) : ℝ) * q = ((m % q + m / q * q : ℕ) : ℝ) by
      push_cast; ring]
    rw [Nat.mod_add_div' m q]
  have h2 : (m : ℝ) / q + e - (((m % q : ℕ) : ℝ) / q + e)
      = ((m : ℝ) - ((m % q : ℕ) : ℝ)) / q := by ring
  rw [h2, hm]
  have h3 : ((m % q : ℕ) : ℝ) + ((m / q : ℕ) : ℝ) * q - ((m % q : ℕ) : ℝ)
      = ((m / q : ℕ) : ℝ) * q := by ring
  rw [h3, mul_div_assoc, div_self hq0, mul_one]
  simp only [Int.cast_natCast]

/-- Reader G's truncated sample value in reader A's form. -/
theorem q_bval {k N q : ℕ} (hq : 2 ≤ q) (d : ℕ) (a : Fin N → Fin k → Fin q) (s : Fin k → Fin q)
    (e : Fin N → ℝ) (i : Fin N) :
    ReaderLat3G.bVal d (rowsG a) s e i
      = ((⌊Int.fract (ReaderLat3A.innerModQ (a i) s + e i) * 2 ^ d⌋₊ : ℕ) : ℚ) / 2 ^ d := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfr : Int.fract (((∑ j, ((rowsG a) j i).val * (s j).val : ℕ) : ℝ) / q + e i)
      = Int.fract (ReaderLat3A.innerModQ (a i) s + e i) := q_fract_eq q hq0 _ _
  unfold ReaderLat3G.bVal ReaderLat3G.trunc
  rw [hfr]
  congr 1
  have hy0 : (0:ℝ) ≤ Int.fract (ReaderLat3A.innerModQ (a i) s + e i) * 2 ^ d :=
    mul_nonneg (Int.fract_nonneg _) (by positivity)
  rw [mul_comm ((2:ℝ) ^ d) (Int.fract (ReaderLat3A.innerModQ (a i) s + e i)),
    ← Int.natCast_floor_eq_floor hy0]
  push_cast
  ring

/-- The truncated integers of an error vector. -/
noncomputable def q_jof {k N q : ℕ} (d : ℕ) (a : Fin N → Fin k → Fin q) (s : Fin k → Fin q)
    (e : Fin N → ℝ) : Fin N → Fin (2 ^ d) :=
  fun i => ⟨⌊Int.fract (ReaderLat3A.innerModQ (a i) s + e i) * 2 ^ d⌋₊,
    q_floor_lt d (ReaderLat3A.innerModQ (a i) s + e i)⟩

theorem q_cs_meas (d : ℕ) (c : ℝ) (t : ℕ) :
    MeasurableSet {x : ℝ | ⌊Int.fract (c + x) * 2 ^ d⌋₊ = t} := by
  have h : Measurable fun x : ℝ => ⌊Int.fract (c + x) * 2 ^ d⌋₊ :=
    Measurable.nat_floor
      ((measurable_fract.comp (measurable_const.add measurable_id)).mul measurable_const)
  exact h (measurableSet_singleton t)

/-! ## Exchanging a `tsum` and a finite sum -/

theorem q_swap {Z J : Type} [Fintype J] (G : Z → J → ℝ≥0∞) :
    ∑' z, ∑ j, G z j = ∑ j, ∑' z, G z j := by
  calc ∑' z, ∑ j, G z j = ∑' z, ∑' j, G z j := tsum_congr fun z => (tsum_fintype _).symm
    _ = ∑' j, ∑' z, G z j := ENNReal.tsum_comm
    _ = ∑ j, ∑' z, G z j := tsum_fintype _

/-! ## The failure set as a disjoint union of boxes -/

theorem q_measure_split {k N q : ℕ} (hq : 2 ≤ q) (d : ℕ) (α : ℝ) (hα : 0 < α)
    (a : Fin N → Fin k → Fin q) (s : Fin k → Fin q) (z : Fin N → Fin N → ℤ)
    (f : List Bool → List Bool) :
    (Measure.pi (fun _ : Fin N => ReaderLat3G.nu α))
        {e : Fin N → ℝ |
          f (ReaderLat3G.encInput k N q (rowsG a) (ReaderLat3G.bVal d (rowsG a) s e) z) ≠
            ReaderLat3G.encSecret s}
      = ∑ j : Fin N → Fin (2 ^ d),
          (∏ i, ReaderLat3A.nu1 α
              {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)}) *
            (if f (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z) =
                ReaderLat3G.encSecret s then 0 else 1) := by
  classical
  have hprob : IsProbabilityMeasure (ReaderLat3G.nu α) := by
    unfold ReaderLat3G.nu; infer_instance
  have hbval : ∀ e : Fin N → ℝ,
      ReaderLat3G.bVal d (rowsG a) s e = fun i => ((q_jof d a s e i : ℕ) : ℚ) / 2 ^ d := by
    intro e; funext i; exact q_bval hq d a s e i
  have hmem : ∀ (e : Fin N → ℝ) (j : Fin N → Fin (2 ^ d)),
      e ∈ Set.univ.pi (fun i =>
          {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)}) ↔
        q_jof d a s e = j := by
    intro e j
    rw [Set.mem_univ_pi]
    constructor
    · intro h; funext i; exact Fin.ext (h i)
    · intro h i; rw [← h]; rfl
  have hdisj : ∀ T : Finset (Fin N → Fin (2 ^ d)), (↑T : Set (Fin N → Fin (2 ^ d))).PairwiseDisjoint
      (fun j => Set.univ.pi (fun i =>
        {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)})) := by
    intro T j1 _ j2 _ hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro e h1 h2
    exact hne (((hmem e j1).1 h1).symm.trans ((hmem e j2).1 h2))
  have hunion : {e : Fin N → ℝ |
        f (ReaderLat3G.encInput k N q (rowsG a) (ReaderLat3G.bVal d (rowsG a) s e) z) ≠
          ReaderLat3G.encSecret s}
      = ⋃ j ∈ (Finset.univ.filter fun j : Fin N → Fin (2 ^ d) =>
            f (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z) ≠
              ReaderLat3G.encSecret s),
          Set.univ.pi (fun i =>
            {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)}) := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      refine ⟨q_jof d a s e, ?_, (hmem e _).2 rfl⟩
      rw [hbval e] at h
      exact h
    · rintro ⟨j, hj, hjm⟩
      rw [hbval e, (hmem e j).1 hjm]
      exact hj
  have hpi : ∀ j : Fin N → Fin (2 ^ d),
      (Measure.pi (fun _ : Fin N => ReaderLat3G.nu α)) (Set.univ.pi (fun i =>
          {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)}))
        = ∏ i, ReaderLat3A.nu1 α
            {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)} := by
    intro j
    rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ => by rw [q_nu_eq α hα]
  rw [hunion, measure_biUnion_finset (hdisj _)
    (fun j _ => MeasurableSet.univ_pi fun i =>
      q_cs_meas d (ReaderLat3A.innerModQ (a i) s) (j i : ℕ)),
    Finset.sum_congr rfl (fun j _ => hpi j), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : f (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z) =
      ReaderLat3G.encSecret s
  · simp [hc]
  · simp [hc]

/-! ## The main theorem -/

theorem failProb_eq {k N q : ℕ} (hq : 2 ≤ q) (d : ℕ) (α : ℝ) (hα : 0 < α) (s : Fin k → Fin q)
    (κ : (Fin k → Fin N → Fin q) → PMF (Fin N → Fin N → ℤ)) (f : List Bool → List Bool) :
    ReaderLat3G.failProb d α s κ f =
      Bridge3.failA k N q d α s (fun a => κ (rowsG a)) (fun a j z =>
        if f (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z) = ReaderLat3G.encSecret s
        then 0 else 1) := by
  classical
  have hcard : (Fintype.card (Fin k → Fin N → Fin q) : ℝ≥0∞) = (q : ℝ≥0∞) ^ (k * N) := by
    have h1 : Fintype.card (Fin k → Fin N → Fin q) = q ^ (k * N) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, Nat.mul_comm]
    rw [h1, Nat.cast_pow]
  unfold ReaderLat3G.failProb Bridge3.failA
  refine (Fintype.sum_equiv (q_rowsEquiv k N q) _ _ ?_).symm
  intro a
  simp only [q_rowsEquiv_apply]
  have hkey : (∑' z : Fin N → Fin N → ℤ, κ (rowsG a) z *
        (Measure.pi (fun _ : Fin N => ReaderLat3G.nu α))
          {e : Fin N → ℝ | f (ReaderLat3G.encInput k N q (rowsG a)
            (ReaderLat3G.bVal d (rowsG a) s e) z) ≠ ReaderLat3G.encSecret s})
      = ∑ j : Fin N → Fin (2 ^ d),
          (∏ i, ReaderLat3A.nu1 α
            {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)}) *
            ∑' z : Fin N → Fin N → ℤ, κ (rowsG a) z *
              (if f (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z)
                = ReaderLat3G.encSecret s then 0 else 1) := by
    have step1 : ∀ z : Fin N → Fin N → ℤ,
        κ (rowsG a) z * (Measure.pi (fun _ : Fin N => ReaderLat3G.nu α))
            {e : Fin N → ℝ | f (ReaderLat3G.encInput k N q (rowsG a)
              (ReaderLat3G.bVal d (rowsG a) s e) z) ≠ ReaderLat3G.encSecret s}
          = ∑ j : Fin N → Fin (2 ^ d), κ (rowsG a) z *
              ((∏ i, ReaderLat3A.nu1 α
                  {x : ℝ | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + x) * 2 ^ d⌋₊ = (j i : ℕ)}) *
                (if f (ReaderLat3G.encInput k N q (rowsG a) (fun i => ((j i : ℕ) : ℚ) / 2 ^ d) z)
                  = ReaderLat3G.encSecret s then 0 else 1)) := by
      intro z
      rw [q_measure_split hq d α hα a s z f, Finset.mul_sum]
    rw [tsum_congr step1, q_swap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by ring
  rw [hcard, hkey, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

end G3

#print axioms G3.failProb_eq
