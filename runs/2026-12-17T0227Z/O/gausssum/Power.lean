import Mathlib
import Readings.gausssum
import OAI.NumberTheory.CubicMoment.Theta.CubicThetaMains
import OAI.NumberTheory.CubicGram.Jacobi
import OAI.NumberTheory.CubicGram.GaussCharacters

/-!
# O127, reader A's power cancellation, closed (run 2026-12-17T0227Z)

Reader A's `reading_power_cancellation` (for every integer `k` with `3 ∤ k` and `|k| > 1`,
`∑_{Nπ ≤ X} G(π)^k = o(X^{5/6}/log X)`) has no frozen statement; the 2026-12-12T0228Z adjudication filed it
"not CLOSABLE" because it needs the Gauss-sum cube identity, absent from Mathlib. OpenAI's own library proves it:
`OAI.CubicFirstMoment.gaussAtPrime_cube` (`G(π)³ = -π/√Nπ`, `CubicGram/Jacobi.lean`) and
`OAI.CubicFirstMoment.norm_gaussAtPrime` (`‖G(π)‖ = 1`, `CubicGram/GaussCharacters.lean`), both in the import
closure of the solution module. With `u = π/|π| = θ₁(π)` and `k = 3m + r`:
* `r = 1`: `G^k = (-1)^m θ_m G` and `m ≠ 0` (else `k = 1`);
* `r = 2`: `G² = G³ G⁻¹ = -u·conj G`, so `G^k = (-1)^(m+1) conj(θ_{-(m+1)} G)` and `m + 1 ≠ 0` (else `k = -1`);
so the frozen `patterson_angularCancellation` (mode `m`, resp. `-(m+1)`) gives the claim, conjugation and a unit
factor preserving norms. The module imports the library, so it cannot share an environment with the challenge:
the bridges of `runs/2026-12-03T0028Z/O/gausssum/closure/Closure.lean` (reader A's `G` and `primeSum` equal the
frozen ones at primary primes) are repeated below unchanged, under another namespace.
-/

namespace GaussSumPowerClosure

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

/-! ### Powers of the Gauss sum through the cube identity -/

/-- The unit `u = π/|π|`. -/
noncomputable def unitOf (p : 𝔼) : ℂ := (p : ℂ) / ((‖(p : ℂ)‖ : ℝ) : ℂ)

theorem norm_unitOf (p : 𝔼) (hp : p ≠ 0) : ‖unitOf p‖ = 1 := by
  have h0 : (p : ℂ) ≠ 0 := by
    intro h; apply hp; exact Subtype.ext h
  unfold unitOf
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self (norm_ne_zero_iff.mpr h0)

theorem unitOf_ne_zero (p : 𝔼) (hp : p ≠ 0) : unitOf p ≠ 0 := by
  intro h; have := norm_unitOf p hp; rw [h, norm_zero] at this; exact zero_ne_one this

theorem star_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

theorem theta_eq (l : ℤ) (p : 𝔼) : OAI.CubicFirstMoment.theta l p = unitOf p ^ l := rfl

theorem gauss_ne_zero (p : 𝔼) (hp : primaryPrime p) : gaussAtPrime p ≠ 0 := by
  intro h; have := OAI.CubicFirstMoment.norm_gaussAtPrime hp; rw [h, norm_zero] at this
  exact zero_ne_one this

theorem gauss_cube (p : 𝔼) (hp : primaryPrime p) : gaussAtPrime p ^ 3 = -unitOf p := by
  rw [OAI.CubicFirstMoment.gaussAtPrime_cube hp, unitOf, neg_div]
  congr 2

/-- `G^k` for `k = 3m + 1`. -/
theorem gauss_zpow_one (p : 𝔼) (hp : primaryPrime p) (m : ℤ) :
    gaussAtPrime p ^ (3 * m + 1) = (-1 : ℂ) ^ m * (unitOf p ^ m * gaussAtPrime p) := by
  have hG := gauss_ne_zero p hp
  rw [zpow_add₀ hG, zpow_mul, zpow_ofNat, gauss_cube p hp, zpow_one, neg_eq_neg_one_mul, mul_zpow]
  ring

/-- `G^k` for `k = 3m + 2`, through `G⁻¹ = conj G`. -/
theorem gauss_zpow_two (p : 𝔼) (hp : primaryPrime p) (m : ℤ) :
    gaussAtPrime p ^ (3 * m + 2) =
      (-1 : ℂ) ^ (m + 1) * star (unitOf p ^ (-(m + 1)) * gaussAtPrime p) := by
  have hG := gauss_ne_zero p hp
  have hu := unitOf_ne_zero p hp.2.ne_zero
  have hsu : star (unitOf p) = (unitOf p)⁻¹ := star_eq_inv_of_norm_one (norm_unitOf p hp.2.ne_zero)
  have hsG : star (gaussAtPrime p) = (gaussAtPrime p)⁻¹ :=
    star_eq_inv_of_norm_one (OAI.CubicFirstMoment.norm_gaussAtPrime hp)
  rw [star_mul, hsG, show star (unitOf p ^ (-(m + 1))) = (star (unitOf p)) ^ (-(m + 1)) from
    map_zpow₀ (starRingEnd ℂ) _ _, hsu, inv_zpow', neg_neg]
  have h3 : gaussAtPrime p ^ (3 * m + 2) = (gaussAtPrime p ^ 3) ^ (m + 1) * (gaussAtPrime p)⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ hG]
    congr 1; push_cast; ring
  rw [h3, gauss_cube p hp, neg_eq_neg_one_mul, mul_zpow]
  ring

theorem cutoff_star_mul (c : ℂ) (f g : 𝔼 → ℂ) (hfg : ∀ p, primaryPrime p → f p = c * star (g p)) (X : ℝ) :
    primeCutoffSum f X = c * star (primeCutoffSum g X) := by
  unfold OAI.CubicFirstMoment.primeCutoffSum
  rw [tsum_star, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  split_ifs with h
  · exact hfg p h.1
  · simp

theorem cutoff_mul (c : ℂ) (f g : 𝔼 → ℂ) (hfg : ∀ p, primaryPrime p → f p = c * g p) (X : ℝ) :
    primeCutoffSum f X = c * primeCutoffSum g X := by
  unfold OAI.CubicFirstMoment.primeCutoffSum
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  split_ifs with h
  · exact hfg p h.1
  · simp

theorem norm_neg_one_zpow (m : ℤ) : ‖(-1 : ℂ) ^ m‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

/-- The power cancellation, from the frozen angular cancellation and the library's cube identity. -/
theorem power_cancellation (H : OAI.CubicFirstMoment.AngularCancellationStatement) (k : ℤ)
    (hk3 : ¬ (3 : ℤ) ∣ k) (hk : 1 < |k|) :
    (fun X : ℝ => primeCutoffSum (fun p => gaussAtPrime p ^ k) X) =o[Filter.atTop]
      OAI.CubicFirstMoment.firstMomentScale := by
  have hk' : k = 3 * (k / 3) + k % 3 := by omega
  have hr0 : k % 3 ≠ 0 := fun h => hk3 (Int.dvd_of_emod_eq_zero h)
  have hr : k % 3 = 1 ∨ k % 3 = 2 := by omega
  set m := k / 3 with hm
  rcases hr with hr | hr
  · have hm0 : m ≠ 0 := by
      intro h0; rw [hr, h0] at hk'; rw [hk'] at hk; simp at hk
    have h := (Asymptotics.isLittleO_norm_left).mpr (H m hm0)
    rw [← Asymptotics.isLittleO_norm_left]
    refine h.congr' (Filter.Eventually.of_forall fun X => ?_) (Filter.EventuallyEq.refl _ _)
    dsimp only
    rw [cutoff_mul ((-1 : ℂ) ^ m) (fun p => gaussAtPrime p ^ k)
      (fun p => OAI.CubicFirstMoment.theta m p * gaussAtPrime p) (fun p hp => by
        rw [hk', hr, gauss_zpow_one p hp, theta_eq]) X]
    rw [norm_mul, norm_neg_one_zpow, one_mul]
  · have hm0 : -(m + 1) ≠ 0 := by
      intro h0; have : m = -1 := by omega
      rw [hr, this] at hk'; rw [hk'] at hk; simp at hk
    have h := (Asymptotics.isLittleO_norm_left).mpr (H (-(m + 1)) hm0)
    rw [← Asymptotics.isLittleO_norm_left]
    refine h.congr' (Filter.Eventually.of_forall fun X => ?_) (Filter.EventuallyEq.refl _ _)
    dsimp only
    rw [cutoff_star_mul ((-1 : ℂ) ^ (m + 1)) (fun p => gaussAtPrime p ^ k)
      (fun p => OAI.CubicFirstMoment.theta (-(m + 1)) p * gaussAtPrime p) (fun p hp => by
        rw [hk', hr, gauss_zpow_two p hp, theta_eq]) X]
    rw [norm_mul, norm_neg_one_zpow, one_mul, norm_star]

theorem A_power_of (H : OAI.CubicFirstMoment.AngularCancellationStatement) :
    type_of% @ReaderA.reading_power_cancellation := by
  intro k hk3 hk
  refine (power_cancellation H k hk3 hk).congr (fun X => ?_) (fun X => rfl)
  symm
  apply primeSumA_eq
  intro p hp
  rw [GA_eq p hp]

/-- Reader A's power cancellation, closed from the frozen `patterson_angularCancellation` (resolved in the
library environment to the solution's theorem, whose statement the replay's compare step matched). -/
theorem closure_A_reading_power_cancellation : type_of% @ReaderA.reading_power_cancellation :=
  A_power_of OAI.CubicFirstMoment.patterson_angularCancellation

end GaussSumPowerClosure

#print axioms GaussSumPowerClosure.A_power_of
