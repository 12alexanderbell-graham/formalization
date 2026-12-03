import Readings.gausssum
import ComparatorChallenges.PattersonFirstMoment

/-!
# Closure of the `gausssum` readings against `OAI.CubicFirstMoment` (challenge PattersonFirstMoment, doc 023)

Frozen theorems used: `OAI.CubicFirstMoment.patterson_firstMoment`, `patterson_angularComparison`,
`patterson_angularCancellation`.

## Bridges proved here (no new axioms)
* `ℤ[ω]` facts: `ω³ = 1`, `ω² + ω + 1 = 0`, `conj ω = -1 - ω`; every element is `a + bω` (`mem_iff`);
  `N(a+bω) = a² - ab + b²`, `Tr(a+bω) = 2a - b`, conjugation preserves the ring; `N(π) = 3m+1` for
  primary `π`.
* Non-degeneracy of the frozen definitions: `{p | N p ≤ X}` is finite (`finite_ball`), so the frozen
  `tsum` over all of `Eisenstein` is the finite sum over primary primes (`cutoff_eq`); `ℤ[ω]/(π)` is
  finite for `π ≠ 0` (`finite_quot`), so the frozen `tsum` over residues is a finite sum and the summand
  does not depend on the representative (`term_congr`, using `Tr ∈ ℤ`), giving `gauss_eq` for any
  section of the quotient map (the readers' `Quotient.out` / `surjInv` versus the frozen `Classical.choose`).
* The frozen `cubicSymbolAtPrime` at a primary prime: `0` on multiples of `π` (`sym_dvd`), the unique
  `ω^j` otherwise (`sym_val`, `sym_none`), with uniqueness of `j` (`omega_pow_unique`: `π ∤ ω^j - ω^k`,
  a norm argument) and units of the finite domain `ℤ[ω]/(π)` (`isUnit_mk`).
* Euler's criterion `EulerCriterion` is PROVED (`euler`): Fermat in `ℤ[ω]/(π)` (`fermat`: `π ∣ ℓ` for the
  characteristic `ℓ`, so `Nπ ∈ {ℓ, ℓ²}`, and Frobenius fixes `ℤ` and sends `ω ↦ ω^{Nπ} = ω`).
* Reader C's ring `Subring.closure {ω}` equals the frozen `Algebra.adjoin ℤ {ω}` as a set; `phiC` is the
  identity of `ℂ` as a ring isomorphism; residue rings are matched by `Ideal.quotientEquiv`.

## Links
Reader A (`ReaderA.O` is definitionally the frozen `Eisenstein`; `chi` matched by `chiA_eq`):
* `reading_main` → closed (`closure_A_reading_main`, from `patterson_firstMoment`).
* `reading_angular_comparison` → closed (from `patterson_angularComparison`).
* `reading_angular_cancellation` → closed (from `patterson_angularCancellation`).
* `reading_log_weighted` → open, no frozen statement. It follows from the first moment by partial
  summation (`∑ G(π) log Nπ = S(X) log X - ∫₂^X S(t)/t dt`, `S(t) = O(t^{5/6}/log t)`); missing bridge:
  Abel summation over the norm-ordered primary primes. Scope document silent: undisclosed (it says only
  "sharp-cutoff asymptotic").
* `reading_rational` → constant conjunct closed (`closure_A_reading_rational_const`); the asymptotic
  conjunct is open, no frozen statement: needs the pairing `G(π) + G(π̄) = S_p/√p` (cubic Gauss sums over
  `𝔽_p` identified with the Eisenstein symbol) and the split-prime bookkeeping; undisclosed.
* `reading_power_cancellation` → open, no frozen statement: needs the cube identity
  `g(π)³ = p·π`-type (so `G(π)^{3a+r} = θ_a(π)·G(π)^r` up to conjugation), absent from Mathlib;
  undisclosed.
Reader B (same ring; its symbol returns `ω²` in the last branch, so agreement needs Euler's criterion,
proved here; `chiB_eq`):
* `readingMain` → closed; `readingMainEps` → closed (ε–X₀ form of the closed `readingMain`);
  `readingAngular` → closed; `readingAngularCancellation` → closed.
* `readingLogWeighted` → open, as A's; `readingRational` → constant conjunct closed
  (`closure_B_readingRational_const`), asymptotic conjunct open, as A's.
Reader C (ring transported by `phiC`; `chiC_eq`, `GC_eq`, `sumC_eq`):
* `reading_thm_1_1`, `reading_angular_comparison`, `reading_angular_cancellation` → closed.
* `reading_log_weighted`, `reading_rational_prime` → open, as A's.

No gap theorem (b): every reading with a frozen counterpart is implied by it, and the readers'
definitions agree with the frozen ones at every primary prime (not weaker: the equalities are exact).
-/

namespace GaussSumClosure

open OAI.CubicFirstMoment (eisensteinRing Eisenstein omegaE primary primaryPrime normNat
  cubicSymbolAtPrime additivePhase gaussAtPrime primeCutoffSum residueRepresentative modulus Residues)

local notation "ω₀" => OAI.CubicFirstMoment.omega
local notation "𝔼" => OAI.CubicFirstMoment.Eisenstein

/-! ### The cube root of unity -/

theorem omega_prim : IsPrimitiveRoot ω₀ 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rw [Nat.cast_ofNat] at h
  exact h

theorem omega_cube : ω₀ ^ 3 = 1 := omega_prim.pow_eq_one

theorem omega_sq : ω₀ ^ 2 + ω₀ + 1 = 0 := by
  have h := omega_prim.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h
  linear_combination h

theorem omega_conj : (starRingEnd ℂ) ω₀ = -1 - ω₀ := by
  have hn : ‖ω₀‖ = 1 := omega_prim.norm'_eq_one (by norm_num)
  have h1 : ω₀ * (starRingEnd ℂ) ω₀ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  linear_combination (-(starRingEnd ℂ) ω₀) * omega_cube + ω₀ ^ 2 * h1 + omega_sq

/-! ### Elements of `ℤ[ω]` are `a + b ω` -/

/-- The subalgebra `{a + b ω}`. -/
def latticeSub : Subalgebra ℤ ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * ω₀}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast
    linear_combination ((b : ℂ) * d) * omega_sq
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  algebraMap_mem' := by
    intro r
    exact ⟨r, 0, by simp⟩

theorem mem_iff (z : ℂ) : z ∈ eisensteinRing ↔ ∃ a b : ℤ, z = a + b * ω₀ := by
  constructor
  · intro hz
    have hle : eisensteinRing ≤ latticeSub := by
      unfold OAI.CubicFirstMoment.eisensteinRing
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨0, 1, by simp⟩
    exact hle hz
  · rintro ⟨a, b, rfl⟩
    refine Subalgebra.add_mem _ (Subalgebra.intCast_mem _ a)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ b) ?_)
    exact Algebra.subset_adjoin (Set.mem_singleton _)

theorem rep (x : 𝔼) : ∃ a b : ℤ, (x : ℂ) = a + b * ω₀ := (mem_iff _).1 x.2

theorem normSq_ab (a b : ℤ) :
    Complex.normSq ((a : ℂ) + b * ω₀) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have h : ((Complex.normSq ((a : ℂ) + b * ω₀) : ℝ) : ℂ) = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
    rw [← Complex.mul_conj]
    simp only [map_add, map_mul, map_intCast, omega_conj]
    push_cast
    linear_combination (-(b : ℂ) ^ 2) * omega_sq
  exact_mod_cast h

theorem trace_ab (a b : ℤ) :
    ((a : ℂ) + b * ω₀) + (starRingEnd ℂ) ((a : ℂ) + b * ω₀) = ((2 * a - b : ℤ) : ℂ) := by
  simp only [map_add, map_mul, map_intCast, omega_conj]
  push_cast; ring

theorem conj_mem (x : 𝔼) : (starRingEnd ℂ) (x : ℂ) ∈ eisensteinRing := by
  obtain ⟨a, b, h⟩ := rep x
  rw [mem_iff]
  refine ⟨a - b, -b, ?_⟩
  rw [h]; simp only [map_add, map_mul, map_intCast, omega_conj]; push_cast; ring

/-- The conjugate inside `ℤ[ω]`. -/
noncomputable def conjE (x : 𝔼) : 𝔼 := ⟨(starRingEnd ℂ) (x : ℂ), conj_mem x⟩

theorem mul_conjE (x : 𝔼) : ((x * conjE x : 𝔼) : ℂ) = (Complex.normSq (x : ℂ) : ℂ) := by
  show (x : ℂ) * (starRingEnd ℂ) (x : ℂ) = _
  exact Complex.mul_conj _

theorem normSq_int (x : 𝔼) : ∃ n : ℤ, Complex.normSq (x : ℂ) = n ∧ 0 ≤ n := by
  obtain ⟨a, b, h⟩ := rep x
  refine ⟨a ^ 2 - a * b + b ^ 2, by rw [h, normSq_ab], ?_⟩
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

/-- The norm of a primary element is `3m + 1`. -/
theorem primary_norm (p : 𝔼) (hp : primary p) :
    ∃ m : ℕ, Complex.normSq (p : ℂ) = 3 * m + 1 := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨a, b, h⟩ := rep c
  have hpc : (p : ℂ) = ((1 + 3 * a : ℤ) : ℂ) + ((3 * b : ℤ) : ℂ) * ω₀ := by
    have := congrArg (fun y : 𝔼 => (y : ℂ)) hc
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one] at this
    have h3 : ((3 : 𝔼) : ℂ) = 3 := rfl
    rw [h3, h] at this
    push_cast
    linear_combination this
  have hn := normSq_ab (1 + 3 * a) (3 * b)
  rw [← hpc] at hn
  set M : ℤ := 2 * a + 3 * a ^ 2 - b - 3 * a * b + 3 * b ^ 2 with hM
  have hM0 : 0 ≤ M := by
    have h0 := Complex.normSq_nonneg (p : ℂ)
    rw [hn] at h0
    have : (0 : ℤ) ≤ (1 + 3 * a) ^ 2 - (1 + 3 * a) * (3 * b) + (3 * b) ^ 2 := by exact_mod_cast h0
    nlinarith
  refine ⟨M.toNat, ?_⟩
  rw [hn]
  have : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg hM0
  have h2 : ((1 + 3 * a) ^ 2 - (1 + 3 * a) * (3 * b) + (3 * b) ^ 2 : ℤ) = 3 * (M.toNat : ℤ) + 1 := by
    rw [this, hM]; ring
  rw [h2]; push_cast; ring

theorem normNat_primary (p : 𝔼) (m : ℕ) (hm : Complex.normSq (p : ℂ) = 3 * m + 1) :
    normNat p = 3 * m + 1 := by
  unfold OAI.CubicFirstMoment.normNat OAI.CubicFirstMoment.norm
  rw [hm]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (3 * m + 1)

theorem exp_primary (p : 𝔼) (m : ℕ) (hm : Complex.normSq (p : ℂ) = 3 * m + 1) :
    (normNat p - 1) / 3 = m := by
  rw [normNat_primary p m hm]; omega

/-! ### Finiteness -/

theorem finite_ball (X : ℝ) : {p : 𝔼 | OAI.CubicFirstMoment.norm p ≤ X}.Finite := by
  set K : ℤ := ⌈2 * X⌉
  set T : Set ℂ := (fun ab : ℤ × ℤ => (ab.1 : ℂ) + ab.2 * ω₀) ''
    (Set.Icc (-K) K ×ˢ Set.Icc (-K) K)
  have hT : T.Finite := ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _
  refine (hT.preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq, OAI.CubicFirstMoment.norm] at hp
  obtain ⟨a, b, h⟩ := rep p
  rw [h, normSq_ab] at hp
  push_cast at hp
  have ha : |(a : ℝ)| ≤ (a : ℝ) ^ 2 := by
    have : |a| ≤ a ^ 2 := by
      rcases abs_choice a with h' | h' <;> nlinarith [abs_nonneg a, sq_abs a]
    exact_mod_cast this
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    have : |b| ≤ b ^ 2 := by
      rcases abs_choice b with h' | h' <;> nlinarith [abs_nonneg b, sq_abs b]
    exact_mod_cast this
  have hKa : |(a : ℝ)| ≤ K := by
    have := Int.le_ceil (2 * X)
    nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg (b : ℝ)]
  have hKb : |(b : ℝ)| ≤ K := by
    have := Int.le_ceil (2 * X)
    nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg (a : ℝ)]
  rw [abs_le] at hKa hKb
  refine ⟨(a, b), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h.symm⟩
  · exact_mod_cast (show ((-K : ℤ) : ℝ) ≤ a by push_cast; linarith)
  · exact_mod_cast hKa.2
  · exact_mod_cast (show ((-K : ℤ) : ℝ) ≤ b by push_cast; linarith)
  · exact_mod_cast hKb.2

theorem coe_intE (n : ℤ) : (((n : 𝔼)) : ℂ) = (n : ℂ) := by simp

theorem finite_quot (p : 𝔼) (hp : p ≠ 0) : Finite (𝔼 ⧸ Ideal.span {p}) := by
  obtain ⟨N, hN, hN0⟩ := normSq_int p
  have hNpos : 0 < N := by
    rcases hN0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hN
      push_cast at hN
      have : (p : ℂ) = 0 := Complex.normSq_eq_zero.1 hN
      exact hp (Subtype.ext this)
  have hNmem : ((N : ℤ) : 𝔼) ∈ Ideal.span {p} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨conjE p, Subtype.ext ?_⟩
    rw [mul_conjE, coe_intE, hN]; push_cast; rfl
  have hsub : (Set.univ : Set (𝔼 ⧸ Ideal.span {p})) ⊆
      (fun ab : ℤ × ℤ => Ideal.Quotient.mk _ ((ab.1 : 𝔼) + (ab.2 : 𝔼) * omegaE)) ''
        (Set.Ico 0 N ×ˢ Set.Ico 0 N) := by
    intro q _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, b, h⟩ := rep x
    refine ⟨(a % N, b % N), ⟨⟨Int.emod_nonneg _ hNpos.ne', Int.emod_lt_of_pos _ hNpos⟩,
      ⟨Int.emod_nonneg _ hNpos.ne', Int.emod_lt_of_pos _ hNpos⟩⟩, ?_⟩
    rw [Ideal.Quotient.eq]
    have hx : x - ((((a % N : ℤ)) : 𝔼) + ((b % N : ℤ) : 𝔼) * omegaE) =
        ((N : ℤ) : 𝔼) * (((a / N : ℤ) : 𝔼) + ((b / N : ℤ) : 𝔼) * omegaE) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, coe_intE]
      rw [h]
      have e1 := Int.emod_def a N
      have e2 := Int.emod_def b N
      have hw : ((omegaE : 𝔼) : ℂ) = ω₀ := rfl
      rw [hw]
      have e1' : (a : ℂ) = ((a % N : ℤ) : ℂ) + (N : ℂ) * ((a / N : ℤ) : ℂ) := by have := congrArg (fun z : ℤ => (z : ℂ)) e1; push_cast at this; linear_combination -this
      have e2' : (b : ℂ) = ((b % N : ℤ) : ℂ) + (N : ℂ) * ((b / N : ℤ) : ℂ) := by have := congrArg (fun z : ℤ => (z : ℂ)) e2; push_cast at this; linear_combination -this
      rw [e1', e2']; ring
    rw [← neg_sub, hx]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hNmem)
  have hfin : (Set.univ : Set (𝔼 ⧸ Ideal.span {p})).Finite :=
    (((Set.finite_Ico _ _).prod (Set.finite_Ico _ _)).image _).subset hsub
  exact Set.finite_univ_iff.1 hfin


/-! ### Units, uniqueness of the cube root of unity modulo a primary prime -/

theorem coe_omegaE : ((omegaE : 𝔼) : ℂ) = ω₀ := rfl

theorem not_isUnit_zero_quot (p : 𝔼) (hp : Prime p) :
    ¬ IsUnit (0 : 𝔼 ⧸ Ideal.span {p}) := by
  rw [isUnit_zero_iff, Ideal.Quotient.zero_eq_one_iff, Ideal.span_singleton_eq_top]
  exact hp.not_unit

theorem isUnit_mk (p : 𝔼) (hp : Prime p) (v : 𝔼) (hv : ¬ p ∣ v) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {p}) v) := by
  haveI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  haveI := finite_quot p hp.ne_zero
  have hF := Finite.isDomain_to_isField (𝔼 ⧸ Ideal.span {p})
  have hne : Ideal.Quotient.mk (Ideal.span {p}) v ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hv
  obtain ⟨w, hw⟩ := hF.mul_inv_cancel hne
  exact isUnit_iff_exists_inv.2 ⟨w, hw⟩

theorem isUnit_of_normSq_one (p : 𝔼) (h : Complex.normSq (p : ℂ) = 1) : IsUnit p := by
  refine isUnit_iff_exists_inv.2 ⟨conjE p, Subtype.ext ?_⟩
  rw [mul_conjE, h]; simp

theorem normSq_key (z : ℂ) (a b : ℤ) (hz : z = a + b * ω₀) (h3 : a ^ 2 - a * b + b ^ 2 = 3) :
    Complex.normSq z = 3 := by
  rw [hz, normSq_ab, h3]; norm_num

theorem normSq_omega_diff (j k : ℕ) (hj : j < 3) (hk : k < 3) (hjk : j ≠ k) :
    Complex.normSq (ω₀ ^ j - ω₀ ^ k) = 3 := by
  have h2 : ω₀ ^ 2 = -1 - ω₀ := by linear_combination omega_sq
  interval_cases j <;> interval_cases k <;> simp only [pow_zero, pow_one, h2] at hjk ⊢ <;>
    (try exact absurd rfl hjk)
  · exact normSq_key _ 1 (-1) (by push_cast; ring) (by norm_num)
  · exact normSq_key _ 2 1 (by push_cast; ring) (by norm_num)
  · exact normSq_key _ (-1) 1 (by push_cast; ring) (by norm_num)
  · exact normSq_key _ 1 2 (by push_cast; ring) (by norm_num)
  · exact normSq_key _ (-2) (-1) (by push_cast; ring) (by norm_num)
  · exact normSq_key _ (-1) (-2) (by push_cast; ring) (by norm_num)

theorem omega_pow_unique (p : 𝔼) (hp : primaryPrime p) (j k : Fin 3)
    (h : Ideal.Quotient.mk (Ideal.span {p}) (omegaE ^ (j : ℕ)) =
      Ideal.Quotient.mk (Ideal.span {p}) (omegaE ^ (k : ℕ))) : j = k := by
  by_contra hjk
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  have hc' : ω₀ ^ (j : ℕ) - ω₀ ^ (k : ℕ) = (p : ℂ) * (c : ℂ) := by
    have := congrArg Subtype.val hc
    simpa [Subalgebra.coe_pow, coe_omegaE] using this
  have hn := congrArg Complex.normSq hc'
  rw [Complex.normSq_mul, normSq_omega_diff j k j.2 k.2 (fun h' => hjk (Fin.ext h'))] at hn
  obtain ⟨m, hm⟩ := primary_norm p hp.1
  obtain ⟨t, ht, ht0⟩ := normSq_int c
  rw [hm, ht] at hn
  have hz : (3 : ℤ) = (3 * m + 1) * t := by exact_mod_cast hn
  have hm0 : m = 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact h0
    · exfalso
      have h1 : (1 : ℤ) ≤ m := by exact_mod_cast h0
      rcases (show t = 0 ∨ 1 ≤ t by omega) with h2 | h2
      · rw [h2] at hz; simp at hz
      · nlinarith
  subst hm0
  apply hp.2.not_unit
  exact isUnit_of_normSq_one p (by rw [hm]; simp)

/-! ### The frozen cubic symbol at a primary prime -/

theorem sym_dvd (p v : 𝔼) (hp : Prime p) (hv : p ∣ v) : cubicSymbolAtPrime p v = 0 := by
  unfold OAI.CubicFirstMoment.cubicSymbolAtPrime
  have h0 : Ideal.Quotient.mk (modulus p) v = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton.2 hv
  rw [if_neg]
  rw [h0]; exact not_isUnit_zero_quot p hp

theorem sym_val (p v : 𝔼) (hp : primaryPrime p) (hv : ¬ p ∣ v) (m : ℕ)
    (hm : Complex.normSq (p : ℂ) = 3 * m + 1) (j : Fin 3)
    (hj : Ideal.Quotient.mk (Ideal.span {p}) (v ^ m) =
      Ideal.Quotient.mk (Ideal.span {p}) (omegaE ^ (j : ℕ))) :
    cubicSymbolAtPrime p v = ω₀ ^ (j : ℕ) := by
  unfold OAI.CubicFirstMoment.cubicSymbolAtPrime
  have hu : IsUnit (Ideal.Quotient.mk (modulus p) v) := isUnit_mk p hp.2 v hv
  rw [if_pos hu]
  have hex : ∃ j : Fin 3, Ideal.Quotient.mk (modulus p) (v ^ ((normNat p - 1) / 3)) =
      Ideal.Quotient.mk (modulus p) (omegaE ^ (j : ℕ)) := ⟨j, by rw [exp_primary p m hm]; exact hj⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  generalize Classical.choose hex = c at hs ⊢
  rw [exp_primary p m hm] at hs
  have := omega_pow_unique p hp _ _ (hs.symm.trans hj)
  rw [this]

theorem sym_none (p v : 𝔼) (hp : primaryPrime p) (hv : ¬ p ∣ v) (m : ℕ)
    (hm : Complex.normSq (p : ℂ) = 3 * m + 1)
    (hn : ∀ j : Fin 3, Ideal.Quotient.mk (Ideal.span {p}) (v ^ m) ≠
      Ideal.Quotient.mk (Ideal.span {p}) (omegaE ^ (j : ℕ))) :
    cubicSymbolAtPrime p v = 0 := by
  unfold OAI.CubicFirstMoment.cubicSymbolAtPrime
  have hu : IsUnit (Ideal.Quotient.mk (modulus p) v) := isUnit_mk p hp.2 v hv
  rw [if_pos hu, dif_neg]
  rintro ⟨j, hj⟩
  rw [exp_primary p m hm] at hj
  exact hn j hj

theorem sym_congr (p x y : 𝔼)
    (h : Ideal.Quotient.mk (modulus p) x = Ideal.Quotient.mk (modulus p) y) :
    cubicSymbolAtPrime p x = cubicSymbolAtPrime p y := by
  have hpow : ∀ n : ℕ, Ideal.Quotient.mk (modulus p) (x ^ n) =
      Ideal.Quotient.mk (modulus p) (y ^ n) := by
    intro n; rw [map_pow, map_pow, h]
  unfold OAI.CubicFirstMoment.cubicSymbolAtPrime
  rw [hpow ((normNat p - 1) / 3), h]

theorem phase_congr (p x y : 𝔼) (hp : p ≠ 0) (h : p ∣ x - y) :
    additivePhase p x = additivePhase p y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, b, hab⟩ := rep c
  have hx : (x : ℂ) = y + p * c := by
    have := congrArg Subtype.val hc
    push_cast at this
    linear_combination this
  have hp' : (p : ℂ) ≠ 0 := fun h0 => hp (Subtype.ext h0)
  have hdiv : (x : ℂ) / p = (y : ℂ) / p + c := by rw [hx]; field_simp
  have hT : (c : ℂ) + (starRingEnd ℂ) (c : ℂ) = ((2 * a - b : ℤ) : ℂ) := by
    rw [hab]; exact trace_ab a b
  unfold OAI.CubicFirstMoment.additivePhase
  dsimp only
  rw [hdiv, star_add, show star (c : ℂ) = (starRingEnd ℂ) (c : ℂ) from rfl]
  calc Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((y : ℂ) / p + c + (star ((y : ℂ) / p) + (starRingEnd ℂ) (c : ℂ))))
        = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((y : ℂ) / p + star ((y : ℂ) / p)) +
            ((2 * a - b : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
          congr 1; linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hT
    _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The frozen Gauss-sum summand. -/
noncomputable def term (p v : 𝔼) : ℂ := cubicSymbolAtPrime p v * additivePhase p v

theorem term_congr (p x y : 𝔼) (hp : p ≠ 0)
    (h : Ideal.Quotient.mk (modulus p) x = Ideal.Quotient.mk (modulus p) y) :
    term p x = term p y := by
  unfold term
  rw [sym_congr p x y h, phase_congr p x y hp]
  rw [Ideal.Quotient.eq] at h
  exact Ideal.mem_span_singleton.1 h

theorem gauss_eq (p : 𝔼) (hp : p ≠ 0) (s : Residues p → 𝔼)
    (hs : ∀ q, Ideal.Quotient.mk (modulus p) (s q) = q) :
    gaussAtPrime p = ((Real.sqrt (OAI.CubicFirstMoment.norm p) : ℂ))⁻¹ *
      ∑ᶠ q : Residues p, term p (s q) := by
  haveI : Finite (Residues p) := finite_quot p hp
  haveI := Fintype.ofFinite (Residues p)
  unfold OAI.CubicFirstMoment.gaussAtPrime
  rw [tsum_fintype, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  show term p _ = term p _
  apply term_congr p _ _ hp
  rw [hs]
  unfold OAI.CubicFirstMoment.residueRepresentative
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective q)

/-! ### The frozen prime sum is a finite sum -/

theorem cutoff_eq (f : 𝔼 → ℂ) (X : ℝ) :
    primeCutoffSum f X =
      ∑ᶠ p ∈ {p : 𝔼 | primaryPrime p ∧ OAI.CubicFirstMoment.norm p ≤ X}, f p := by
  have hs : {p : 𝔼 | primaryPrime p ∧ OAI.CubicFirstMoment.norm p ≤ X}.Finite :=
    (finite_ball X).subset (fun p hp => hp.2)
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  unfold OAI.CubicFirstMoment.primeCutoffSum
  rw [tsum_eq_sum (s := hs.toFinset)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp
    rw [if_pos hp]
  · intro p hp
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hp
    rw [if_neg hp]

theorem cube_root (ζ : 𝔼) (h : ζ ^ 3 = 1) : ∃ j : Fin 3, ζ = omegaE ^ (j : ℕ) := by
  have hz : (ζ : ℂ) ^ 3 = 1 := by
    have := congrArg Subtype.val h; simpa [Subalgebra.coe_pow] using this
  have hprod : ((ζ : ℂ) - 1) * ((ζ : ℂ) - ω₀) * ((ζ : ℂ) - ω₀ ^ 2) = 0 := by
    linear_combination hz + (-(ζ : ℂ) ^ 2 + ω₀ * ζ) * omega_sq - omega_cube
  rcases mul_eq_zero.1 hprod with h12 | h3
  · rcases mul_eq_zero.1 h12 with h1 | h2
    · refine ⟨0, Subtype.ext ?_⟩
      show (ζ : ℂ) = ((omegaE ^ 0 : 𝔼) : ℂ)
      rw [Subalgebra.coe_pow, coe_omegaE]; linear_combination h1
    · refine ⟨1, Subtype.ext ?_⟩
      show (ζ : ℂ) = ((omegaE ^ 1 : 𝔼) : ℂ)
      rw [Subalgebra.coe_pow, coe_omegaE]; linear_combination h2
  · refine ⟨2, Subtype.ext ?_⟩
    show (ζ : ℂ) = ((omegaE ^ 2 : 𝔼) : ℂ)
    rw [Subalgebra.coe_pow, coe_omegaE]; linear_combination h3


theorem omegaE_pow_cube (j : ℕ) : (omegaE ^ j) ^ 3 = (1 : 𝔼) := by
  apply Subtype.ext
  rw [Subalgebra.coe_pow, Subalgebra.coe_pow, coe_omegaE, ← pow_mul, mul_comm, pow_mul,
    omega_cube, one_pow]
  rfl

/-! ### Reader A: same ring (`ReaderA.O` is definitionally the frozen `Eisenstein`) -/

theorem chiA_eq (p v : 𝔼) (hp : primaryPrime p) : ReaderA.chi p v = cubicSymbolAtPrime p v := by
  obtain ⟨m, hm⟩ := primary_norm p hp.1
  by_cases hv : p ∣ v
  · rw [sym_dvd p v hp.2 hv]
    unfold ReaderA.chi
    have hv' : @Dvd.dvd ReaderA.O _ p v := hv
    rw [if_pos hv']
  · unfold ReaderA.chi
    have hv' : ¬ @Dvd.dvd ReaderA.O _ p v := hv
    rw [if_neg hv']
    split_ifs with hA
    · obtain ⟨hζ, m', hm', hdiv⟩ := Classical.choose_spec hA
      generalize Classical.choose hA = ζ at hζ hdiv ⊢
      obtain ⟨k, hζk⟩ := cube_root ζ hζ
      have hmm : m' = m := by
        have h1 : (3 * m' + 1 : ℝ) = 3 * m + 1 := by rw [hm']; exact hm
        have h2 : (m' : ℝ) = m := by linarith
        exact_mod_cast h2
      subst hmm
      rw [hζk] at hdiv
      have hk : Ideal.Quotient.mk (Ideal.span {p}) (v ^ m') =
          Ideal.Quotient.mk (Ideal.span {p}) (omegaE ^ (k : ℕ)) := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hdiv
      rw [sym_val p v hp hv m' hm k hk, hζk]
      show ((omegaE ^ (k : ℕ) : 𝔼) : ℂ) = _
      rw [Subalgebra.coe_pow, coe_omegaE]
    · rw [sym_none p v hp hv m hm ?_]
      intro j hj
      apply hA
      refine ⟨omegaE ^ (j : ℕ), ?_, m, ?_, ?_⟩
      · exact omegaE_pow_cube j
      · show (3 * m + 1 : ℝ) = Complex.normSq (p : ℂ)
        rw [hm]
      · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hj
        exact hj

theorem phaseA_eq (p v : 𝔼) :
    ReaderA.e (ReaderA.Tr ((v : ℂ) / (p : ℂ))) = additivePhase p v := rfl

theorem GA_eq (p : 𝔼) (hp : primaryPrime p) : ReaderA.G p = gaussAtPrime p := by
  rw [gauss_eq p hp.2.ne_zero (fun q => Quotient.out q) (fun q => Quotient.out_eq q)]
  unfold ReaderA.G
  congr 1
  · push_cast; rw [one_div]; rfl
  · refine finsum_congr fun q => ?_
    unfold ReaderA.gaussTerm term
    rw [show ReaderA.chi p (Quotient.out q) = cubicSymbolAtPrime p (Quotient.out q) from
      chiA_eq _ _ hp]
    rfl

theorem primeSumA_eq (f : ReaderA.O → ℂ) (g : 𝔼 → ℂ)
    (hfg : ∀ p : 𝔼, primaryPrime p → f p = g p) (X : ℝ) :
    ReaderA.primeSum f X = primeCutoffSum g X := by
  rw [cutoff_eq]
  show ∑ᶠ p ∈ {p : 𝔼 | ReaderA.IsPrimaryPrime p ∧ ReaderA.N p ≤ X}, f p = _
  refine finsum_mem_congr ?_ (fun p hp => hfg p hp.1)
  ext p
  exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, h.2⟩, fun h => ⟨⟨h.1.2, h.1.1⟩, h.2⟩⟩

theorem closure_A_reading_main : type_of% @ReaderA.reading_main := by
  have h := OAI.CubicFirstMoment.patterson_firstMoment
  unfold OAI.CubicFirstMoment.FirstMomentStatement at h
  refine h.congr (fun X => ?_) (fun X => rfl)
  rw [primeSumA_eq ReaderA.G gaussAtPrime (fun p hp => GA_eq p hp) X]
  rfl

theorem closure_A_reading_angular_comparison : type_of% @ReaderA.reading_angular_comparison := by
  intro l
  have h := OAI.CubicFirstMoment.patterson_angularComparison l
  refine h.congr (fun X => ?_) (fun X => rfl)
  symm
  apply primeSumA_eq
  intro p hp
  rw [GA_eq p hp]
  rfl

theorem closure_A_reading_angular_cancellation :
    type_of% @ReaderA.reading_angular_cancellation := by
  intro l hl
  have h := OAI.CubicFirstMoment.patterson_angularCancellation l hl
  refine h.congr (fun X => ?_) (fun X => rfl)
  symm
  apply primeSumA_eq
  intro p hp
  rw [GA_eq p hp]
  rfl


/-! ### Reader B: same ring; its symbol has no `else 0` branch -/

/-- Euler's criterion for the cubic character at a primary prime: `v^{(Nπ-1)/3}` is congruent to a
cube root of unity. Reader B's symbol returns `ω²` whenever `v^{(Nπ-1)/3} ≢ 1, ω`, so it agrees with
the frozen symbol (which returns `0` when no cube root of unity matches) exactly when this holds. -/
def EulerCriterion : Prop :=
  ∀ p v : 𝔼, primaryPrime p → ¬ p ∣ v → ∃ j : Fin 3,
    Ideal.Quotient.mk (Ideal.span {p}) (v ^ ((normNat p - 1) / 3)) =
      Ideal.Quotient.mk (Ideal.span {p}) (omegaE ^ (j : ℕ))

theorem memB_to_mk (p v w : 𝔼) (m : ℕ) (hm : Complex.normSq (p : ℂ) = 3 * m + 1)
    (h : v ^ ((normNat p - 1) / 3) - w ∈ Ideal.span {p}) :
    Ideal.Quotient.mk (Ideal.span {p}) (v ^ m) = Ideal.Quotient.mk (Ideal.span {p}) w := by
  rw [exp_primary p m hm] at h
  exact Ideal.Quotient.eq.2 h

theorem mk_to_memB (p v w : 𝔼) (m : ℕ) (hm : Complex.normSq (p : ℂ) = 3 * m + 1)
    (h : Ideal.Quotient.mk (Ideal.span {p}) (v ^ m) = Ideal.Quotient.mk (Ideal.span {p}) w) :
    v ^ ((normNat p - 1) / 3) - w ∈ Ideal.span {p} := by
  rw [exp_primary p m hm]
  exact Ideal.Quotient.eq.1 h

theorem chiB_eq (hE : EulerCriterion) (p v : 𝔼) (hp : primaryPrime p) :
    ReaderB.chi p v = cubicSymbolAtPrime p v := by
  obtain ⟨m, hm⟩ := primary_norm p hp.1
  unfold ReaderB.chi
  split_ifs with h1 h2 h3
  · rw [sym_dvd p v hp.2 (Ideal.mem_span_singleton.1 h1)]
  · have hv : ¬ p ∣ v := fun h => h1 (Ideal.mem_span_singleton.2 h)
    have hj := memB_to_mk p v 1 m hm h2
    rw [sym_val p v hp hv m hm 0 (by rw [hj]; simp)]
    simp
  · have hv : ¬ p ∣ v := fun h => h1 (Ideal.mem_span_singleton.2 h)
    have hj := memB_to_mk p v omegaE m hm h3
    rw [sym_val p v hp hv m hm 1 (by rw [hj]; simp)]
    simp; rfl
  · have hv : ¬ p ∣ v := fun h => h1 (Ideal.mem_span_singleton.2 h)
    obtain ⟨j, hj⟩ := hE p v hp hv
    rw [exp_primary p m hm] at hj
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact h2 (mk_to_memB p v 1 m hm (by rw [hj]; simp))
    have hj1 : j ≠ 1 := by
      rintro rfl
      exact h3 (mk_to_memB p v omegaE m hm (by rw [hj]; simp))
    have hj2 : j = 2 := by omega
    subst hj2
    rw [sym_val p v hp hv m hm 2 hj]
    rfl

theorem GB_eq (hE : EulerCriterion) (p : 𝔼) (hp : primaryPrime p) :
    ReaderB.G p = gaussAtPrime p := by
  rw [gauss_eq p hp.2.ne_zero (fun q => Quotient.out q) (fun q => Quotient.out_eq q)]
  unfold ReaderB.G
  congr 1
  · rw [one_div]; rfl
  · refine finsum_congr fun q => ?_
    unfold term
    rw [show ReaderB.chi p (Quotient.out q) = cubicSymbolAtPrime p (Quotient.out q) from
      chiB_eq hE _ _ hp]
    rfl

theorem psumB_eq (f : ReaderB.O → ℂ) (g : 𝔼 → ℂ)
    (hfg : ∀ p : 𝔼, primaryPrime p → f p = g p) (X : ℝ) :
    ReaderB.psum f X = primeCutoffSum g X := by
  rw [cutoff_eq]
  unfold ReaderB.psum
  refine finsum_mem_congr (Set.ext fun (p : 𝔼) => ?_) (fun p hp => hfg p hp.1)
  show (Prime p ∧ p - 1 ∈ Ideal.span {(3 : 𝔼)}) ∧ Complex.normSq (p : ℂ) ≤ X ↔
    ((3 : 𝔼) ∣ p - 1 ∧ Prime p) ∧ Complex.normSq (p : ℂ) ≤ X
  rw [Ideal.mem_span_singleton]
  exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, h.2⟩, fun h => ⟨⟨h.1.2, h.1.1⟩, h.2⟩⟩

/-! #### Euler's criterion, proved: Fermat's little theorem in `ℤ[ω]/(π)` via Frobenius -/

theorem omegaE_sq : omegaE ^ 2 + omegaE + 1 = (0 : 𝔼) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_one, Subalgebra.coe_zero,
    coe_omegaE]
  exact omega_sq

theorem omegaE_cube : omegaE ^ 3 = (1 : 𝔼) := by
  have := omegaE_pow_cube 1
  rwa [pow_one] at this

theorem repE (x : 𝔼) : ∃ a b : ℤ, x = (a : 𝔼) + (b : 𝔼) * omegaE := by
  obtain ⟨a, b, h⟩ := rep x
  exact ⟨a, b, Subtype.ext (by rw [h]; simp [coe_omegaE])⟩

theorem frob_step {F : Type*} [CommRing F] (ℓ : ℕ) [ExpChar F ℓ] (a b : ℤ) (w : F) :
    ((a : F) + (b : F) * w) ^ ℓ = (a : F) + (b : F) * w ^ ℓ := by
  rw [← frobenius_def, map_add, map_mul, map_intCast, map_intCast, frobenius_def]

theorem fermat (p : 𝔼) (hp : primaryPrime p) (m : ℕ) (hm : Complex.normSq (p : ℂ) = 3 * m + 1)
    (x : 𝔼) :
    Ideal.Quotient.mk (Ideal.span {p}) x ^ (3 * m + 1) = Ideal.Quotient.mk (Ideal.span {p}) x := by
  haveI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.2.ne_zero).2 hp.2
  haveI : Finite (𝔼 ⧸ Ideal.span {p}) := finite_quot p hp.2.ne_zero
  set ℓ := ringChar (𝔼 ⧸ Ideal.span {p}) with hℓdef
  have hℓ : ℓ.Prime := (CharP.char_is_prime_or_zero (𝔼 ⧸ Ideal.span {p}) ℓ).resolve_right
    (CharP.char_ne_zero_of_finite (𝔼 ⧸ Ideal.span {p}) ℓ)
  haveI : ExpChar (𝔼 ⧸ Ideal.span {p}) ℓ := ExpChar.prime hℓ
  -- `π ∣ ℓ`, hence `Nπ ∣ ℓ²`
  have hdvd : p ∣ (ℓ : 𝔼) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ ℓ
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨t, ht, ht0⟩ := normSq_int c
  have hn := congrArg (fun y : 𝔼 => Complex.normSq (y : ℂ)) hc
  simp only [Subalgebra.coe_mul, Complex.normSq_mul] at hn
  rw [hm, ht] at hn
  have hnat : ((ℓ : 𝔼) : ℂ) = ((ℓ : ℝ) : ℂ) := by simp
  rw [hnat, Complex.normSq_ofReal] at hn
  have hz : ((ℓ ^ 2 : ℕ) : ℤ) = (3 * m + 1 : ℕ) * t := by
    have : ((ℓ : ℝ) * ℓ) = (3 * m + 1) * (t : ℝ) := hn
    push_cast; exact_mod_cast (by nlinarith [this] : ((ℓ : ℝ) ^ 2) = (3 * m + 1) * (t : ℝ))
  have hdiv : (3 * m + 1) ∣ ℓ ^ 2 := by
    refine ⟨t.toNat, ?_⟩
    have : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
    exact_mod_cast (by rw [this]; exact hz : ((ℓ ^ 2 : ℕ) : ℤ) = ((3 * m + 1 : ℕ) : ℤ) * (t.toNat : ℤ))
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow hℓ).1 hdiv
  -- every residue is `a + b ω`; raising to `ℓ^i` fixes `a, b` and sends `ω ↦ ω^{Nπ} = ω`
  obtain ⟨a, b, rfl⟩ := repE x
  have hw : (Ideal.Quotient.mk (Ideal.span {p}) omegaE) ^ (3 * m + 1) =
      Ideal.Quotient.mk (Ideal.span {p}) omegaE := by
    rw [← map_pow, pow_succ, pow_mul, omegaE_cube, one_pow, one_mul]
  simp only [map_add, map_mul, map_intCast]
  set w := Ideal.Quotient.mk (Ideal.span {p}) omegaE
  rw [hi'] at hw ⊢
  interval_cases i
  · exfalso
    have h1 : m = 0 := by simp at hi'; omega
    subst h1
    exact hp.2.not_unit (isUnit_of_normSq_one p (by rw [hm]; simp))
  · rw [pow_one] at hw ⊢
    rw [frob_step ℓ a b w, hw]
  · rw [pow_two, pow_mul] at hw ⊢
    rw [frob_step ℓ a b w, frob_step ℓ a b (w ^ ℓ), hw]

theorem euler : EulerCriterion := by
  intro p v hp hv
  obtain ⟨m, hm⟩ := primary_norm p hp.1
  rw [exp_primary p m hm]
  haveI : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.2.ne_zero).2 hp.2
  have hfr := fermat p hp m hm v
  set x := Ideal.Quotient.mk (Ideal.span {p}) v with hx
  have hx0 : x ≠ 0 := by
    rw [hx, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hv
  have hy3 : (x ^ m) ^ 3 = 1 := by
    have h1 : x * ((x ^ m) ^ 3 - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_mul, ← pow_succ', mul_comm m 3, hfr, sub_self]
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hx0
    · exact sub_eq_zero.1 h
  set w := Ideal.Quotient.mk (Ideal.span {p}) omegaE
  have hw2 : w ^ 2 + w + 1 = 0 := by
    simp only [w, ← map_pow, ← map_add, ← map_one (Ideal.Quotient.mk (Ideal.span {p}))]
    rw [omegaE_sq, map_zero]
  have hw3 : w ^ 3 = 1 := by
    simp only [w, ← map_pow]; rw [omegaE_cube, map_one]
  have hprod : (x ^ m - 1) * (x ^ m - w) * (x ^ m - w ^ 2) = 0 := by
    linear_combination hy3 + (-(x ^ m) ^ 2 + w * x ^ m) * hw2 - hw3
  have hxm : Ideal.Quotient.mk (Ideal.span {p}) (v ^ m) = x ^ m := by rw [hx, map_pow]
  rw [hxm]
  rcases mul_eq_zero.1 hprod with h12 | h3
  · rcases mul_eq_zero.1 h12 with h1 | h2
    · exact ⟨0, by rw [sub_eq_zero.1 h1]; simp⟩
    · exact ⟨1, by rw [sub_eq_zero.1 h2]; simp [w]⟩
  · exact ⟨2, by rw [sub_eq_zero.1 h3]; simp [w]⟩

theorem B_readingMain_of_euler (hE : EulerCriterion) : type_of% @ReaderB.readingMain := by
  have h := OAI.CubicFirstMoment.patterson_firstMoment
  unfold OAI.CubicFirstMoment.FirstMomentStatement at h
  refine h.congr (fun X => ?_) (fun X => rfl)
  rw [psumB_eq ReaderB.G gaussAtPrime (fun p hp => GB_eq hE p hp) X, Complex.ofReal_mul]
  rfl

theorem B_readingMainEps_of_euler (hE : EulerCriterion) : type_of% @ReaderB.readingMainEps := by
  intro ε hε
  have h := (B_readingMain_of_euler hE).bound hε
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max X₁ 2, le_max_right _ _, fun X hX => ?_⟩
  have h1 := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX2 : (2 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hpos : 0 ≤ X ^ ((5 : ℝ) / 6) / Real.log X :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
  rw [Real.norm_of_nonneg hpos] at h1
  exact h1

theorem B_readingAngular_of_euler (hE : EulerCriterion) : type_of% @ReaderB.readingAngular := by
  intro l
  have h := OAI.CubicFirstMoment.patterson_angularComparison l
  refine h.congr (fun X => ?_) (fun X => rfl)
  symm
  apply psumB_eq
  intro p hp
  rw [GB_eq hE p hp]
  rfl

theorem B_readingAngularCancellation_of_euler (hE : EulerCriterion) :
    type_of% @ReaderB.readingAngularCancellation := by
  intro l hl
  have h := OAI.CubicFirstMoment.patterson_angularCancellation l hl
  refine h.congr (fun X => ?_) (fun X => rfl)
  symm
  apply psumB_eq
  intro p hp
  rw [GB_eq hE p hp]
  rfl

/-! ### Reader C: the ring `Subring.closure {ω}` is isomorphic to the frozen one -/

theorem C_le (x : ℂ) (hx : x ∈ ReaderC.EisRing) : x ∈ eisensteinRing := by
  have hle : ReaderC.EisRing ≤ eisensteinRing.toSubring := by
    unfold ReaderC.EisRing
    rw [Subring.closure_le, Set.singleton_subset_iff]
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  exact hle hx

theorem le_C (x : ℂ) (hx : x ∈ eisensteinRing) : x ∈ ReaderC.EisRing := by
  obtain ⟨a, b, rfl⟩ := (mem_iff x).1 hx
  exact add_mem (intCast_mem _ a)
    (mul_mem (intCast_mem _ b) (Subring.subset_closure (Set.mem_singleton _)))

/-- The identity of `ℂ` as a ring isomorphism between reader C's ring and the frozen ring. -/
noncomputable def phiC : ReaderC.EisRing ≃+* 𝔼 where
  toFun x := ⟨x.1, C_le x.1 x.2⟩
  invFun y := ⟨y.1, le_C y.1 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem phiC_omega : phiC ReaderC.omegaE = omegaE := rfl

theorem phiC_dvd (a b : ReaderC.EisRing) : phiC a ∣ phiC b ↔ a ∣ b := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨phiC.symm c, phiC.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply]; exact hc
  · exact map_dvd phiC

theorem chiC_eq (b v : ReaderC.EisRing) (hp : primaryPrime (phiC b)) :
    ReaderC.cubicResidue b v = cubicSymbolAtPrime (phiC b) (phiC v) := by
  obtain ⟨m, hm⟩ := primary_norm (phiC b) hp.1
  have he : (ReaderC.Nb b - 1) / 3 = m := exp_primary (phiC b) m hm
  unfold ReaderC.cubicResidue
  split_ifs with h1 h2
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    rw [sym_dvd _ _ hp.2 (map_dvd phiC h1)]
  · have hv : ¬ phiC b ∣ phiC v := fun hd => h1 (by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact (phiC_dvd _ _).1 hd)
    have hs := Classical.choose_spec h2
    generalize Classical.choose h2 = k at hs ⊢
    rw [he, Ideal.mem_span_singleton] at hs
    have hd := map_dvd phiC hs
    rw [map_sub, map_pow, map_pow, phiC_omega] at hd
    have hk : Ideal.Quotient.mk (Ideal.span {phiC b}) (phiC v ^ m) =
        Ideal.Quotient.mk (Ideal.span {phiC b}) (omegaE ^ (k : ℕ)) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hd
    rw [sym_val _ _ hp hv m hm k hk]
    rfl
  · have hv : ¬ phiC b ∣ phiC v := fun hd => h1 (by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact (phiC_dvd _ _).1 hd)
    rw [sym_none _ _ hp hv m hm]
    intro j hj
    apply h2
    refine ⟨j, ?_⟩
    rw [he, Ideal.mem_span_singleton, ← phiC_dvd, map_sub, map_pow, map_pow, phiC_omega]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hj
    exact hj

theorem GC_eq (b : ReaderC.EisRing) (hp : primaryPrime (phiC b)) :
    ReaderC.G b = gaussAtPrime (phiC b) := by
  have hJ : modulus (phiC b) = (Ideal.span {b}).map (phiC : ReaderC.EisRing →+* 𝔼) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  set Q := Ideal.quotientEquiv (Ideal.span {b}) (modulus (phiC b)) phiC hJ with hQdef
  have hQ : ∀ r, Q r = Ideal.Quotient.mk (modulus (phiC b)) (phiC (ReaderC.rep b r)) := by
    intro r
    conv_lhs => rw [← Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {b})) r]
    rfl
  rw [gauss_eq (phiC b) hp.2.ne_zero (fun q => phiC (ReaderC.rep b (Q.symm q)))
    (fun q => by rw [← hQ, RingEquiv.apply_symm_apply])]
  unfold ReaderC.G
  congr 1
  · rw [one_div]; rfl
  · rw [show (∑ᶠ q : Residues (phiC b), term (phiC b) (phiC (ReaderC.rep b (Q.symm q)))) =
        ∑ᶠ r, term (phiC b) (phiC (ReaderC.rep b r)) from
      finsum_comp_equiv Q.symm.toEquiv (f := fun r => term (phiC b) (phiC (ReaderC.rep b r)))]
    refine finsum_congr fun r => ?_
    unfold term
    rw [chiC_eq _ _ hp]
    rfl

theorem sumC_eq (f : ReaderC.EisRing → ℂ) (g : 𝔼 → ℂ)
    (hfg : ∀ b, primaryPrime (phiC b) → f b = g (phiC b)) (X : ℝ) :
    ∑ᶠ b ∈ ReaderC.primarySet X, f b = primeCutoffSum g X := by
  classical
  rw [cutoff_eq]
  apply finsum_eq_of_bijective phiC phiC.bijective
  intro b
  have hpr : Prime (phiC b) ↔ Prime b := MulEquiv.prime_iff phiC.toMulEquiv
  have hpri : ReaderC.IsPrimary b ↔ primary (phiC b) := by
    show (3 : ReaderC.EisRing) ∣ b - 1 ↔ (3 : 𝔼) ∣ phiC b - 1
    rw [← phiC_dvd, map_sub, map_one, map_ofNat]
  have hiff : b ∈ ReaderC.primarySet X ↔
      phiC b ∈ {p : 𝔼 | primaryPrime p ∧ OAI.CubicFirstMoment.norm p ≤ X} := by
    show (Prime b ∧ ReaderC.IsPrimary b ∧ ReaderC.normE (b : ℂ) ≤ X) ↔
      ((primary (phiC b) ∧ Prime (phiC b)) ∧ Complex.normSq (b : ℂ) ≤ X)
    rw [hpr, hpri]
    exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩
  by_cases hb : b ∈ ReaderC.primarySet X
  · rw [finsum_eq_if, finsum_eq_if, if_pos hb, if_pos (hiff.1 hb), hfg b (hiff.1 hb).1]
  · rw [finsum_eq_if, finsum_eq_if, if_neg hb, if_neg (mt hiff.2 hb)]

theorem closure_C_reading_thm_1_1 : type_of% @ReaderC.reading_thm_1_1 := by
  have h := OAI.CubicFirstMoment.patterson_firstMoment
  unfold OAI.CubicFirstMoment.FirstMomentStatement at h
  refine h.congr (fun X => ?_) (fun X => rfl)
  unfold ReaderC.primarySum
  rw [sumC_eq ReaderC.G gaussAtPrime (fun b hb => GC_eq b hb) X]
  rfl

theorem closure_C_reading_angular_comparison : type_of% @ReaderC.reading_angular_comparison := by
  intro l
  have h := OAI.CubicFirstMoment.patterson_angularComparison l
  refine h.congr (fun X => ?_) (fun X => rfl)
  symm
  apply sumC_eq
  intro b hb
  rw [GC_eq b hb]
  rfl

theorem closure_C_reading_angular_cancellation :
    type_of% @ReaderC.reading_angular_cancellation := by
  intro l hl
  have h := OAI.CubicFirstMoment.patterson_angularCancellation l hl
  refine h.congr (fun X => ?_) (fun X => rfl)
  symm
  apply sumC_eq
  intro b hb
  rw [GC_eq b hb]
  rfl


/-! ### Reader B, unconditionally (Euler's criterion proved above) -/

theorem closure_B_readingMain : type_of% @ReaderB.readingMain := B_readingMain_of_euler euler

theorem closure_B_readingMainEps : type_of% @ReaderB.readingMainEps :=
  B_readingMainEps_of_euler euler

theorem closure_B_readingAngular : type_of% @ReaderB.readingAngular :=
  B_readingAngular_of_euler euler

theorem closure_B_readingAngularCancellation : type_of% @ReaderB.readingAngularCancellation :=
  B_readingAngularCancellation_of_euler euler

/-! ### The constant conjunct of the rational-prime readings (the asymptotic conjunct is open) -/

theorem closure_A_reading_rational_const :
    (3 : ℝ) / 5 * ReaderA.cStar = (2 * Real.pi) ^ ((2 : ℝ) / 3) / (5 * Real.Gamma (2 / 3)) := by
  unfold ReaderA.cStar; ring

theorem closure_B_readingRational_const :
    3 / 5 * ReaderB.cstar = (2 * Real.pi) ^ ((2 : ℝ) / 3) / (5 * Real.Gamma (2 / 3)) := by
  unfold ReaderB.cstar; ring

end GaussSumClosure

#print axioms GaussSumClosure.closure_A_reading_main
#print axioms GaussSumClosure.closure_A_reading_angular_comparison
#print axioms GaussSumClosure.closure_A_reading_angular_cancellation
#print axioms GaussSumClosure.closure_C_reading_thm_1_1
#print axioms GaussSumClosure.closure_C_reading_angular_comparison
#print axioms GaussSumClosure.closure_C_reading_angular_cancellation
#print axioms GaussSumClosure.closure_B_readingMain
#print axioms GaussSumClosure.closure_B_readingMainEps
#print axioms GaussSumClosure.closure_B_readingAngular
#print axioms GaussSumClosure.closure_B_readingAngularCancellation
#print axioms GaussSumClosure.closure_A_reading_rational_const
#print axioms GaussSumClosure.closure_B_readingRational_const
