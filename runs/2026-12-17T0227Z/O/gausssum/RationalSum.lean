import Mathlib
import Closure.GaussSumRationalPair
import Closure.GaussSumRationalKummer
import OAI.NumberTheory.CubicMoment.Estimates.PrimaryPrimePNTProofCounting

/-! # O127 rational form, step 4 (run 2026-12-17T0227Z): the frozen prime sum in rational-prime form.

`∑_{Nπ ≤ X} G(π) = ∑_{p ≤ X, p ≡ 1 (3)} S_p/√p + R(X)`, `‖R(X)‖ ≤ 2(⌊√X⌋ + 1)`:
* each rational `p ≡ 1 (3)` has exactly the two primary primes `π, π̄` of norm `p` (OpenAI's
  `exists_primaryPrime_norm_of_mod_one`, `primaryPrime_normFiber_card_eq_two`,
  `primaryPrime_ne_conjugate_of_prime_norm`), and `G(π) + G(π̄) = S_p/√p` (steps 2, 3);
* every primary prime of prime norm has norm `≡ 1 (3)` (`primaryPrime_norm_prime_mod_one`);
* the others have square norm, at most `2(⌊√X⌋ + 1)` of them (`primaryPrime_squareNorm_count_le`), and
  `‖G‖ = 1`. -/

namespace GaussSumRational

open OAI.CubicFirstMoment (Eisenstein primaryPrime Residues conjugate gaussAtPrime normNat primeCutoff)

local notation "𝔼" => OAI.CubicFirstMoment.Eisenstein

/-- The rational primes `p ≤ X`, `p ≡ 1 (mod 3)`. -/
noncomputable def ratPrimes (X : ℝ) : Finset ℕ := (Nat.primesLE ⌊X⌋₊).filter (fun p => p % 3 = 1)

theorem pair_kummer {π : 𝔼} (hp : primaryPrime π) (hn : (normNat π).Prime) :
    gaussAtPrime π + gaussAtPrime (conjugate π) =
      kummer (normNat π) / (Real.sqrt (normNat π) : ℂ) := by
  classical
  have : Finite (Residues π) := OAI.CubicFirstMoment.finite_residues hp.2.ne_zero
  let _ : Fintype (Residues π) := Fintype.ofFinite _
  have h := pair_sum hp
  rw [residue_sum_eq_kummer hp hn] at h
  have hN : OAI.CubicFirstMoment.norm π = (normNat π : ℝ) := (OAI.CubicFirstMoment.normNat_cast π).symm
  rw [hN] at h
  have hs : (Real.sqrt (normNat π) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hn.pos)).ne'
  rw [← h]; field_simp

theorem fiber_sum {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) {X : ℝ} (hpX : (p : ℝ) ≤ X) :
    ∑ z ∈ (primeCutoff X).filter (fun z => normNat z = p), gaussAtPrime z =
      kummer p / (Real.sqrt p : ℂ) := by
  classical
  obtain ⟨π, hπ, hπn⟩ := OAI.CubicFirstMoment.exists_primaryPrime_norm_of_mod_one hp hmod
  have hne : π ≠ conjugate π := OAI.CubicFirstMoment.primaryPrime_ne_conjugate_of_prime_norm (hπn ▸ hp)
  have hmem : ∀ z, primaryPrime z → normNat z = p → z ∈ (primeCutoff X).filter (fun z => normNat z = p) := by
    intro z hz hzn
    refine Finset.mem_filter.mpr ⟨OAI.CubicFirstMoment.mem_primeCutoff.mpr ⟨hz, ?_⟩, hzn⟩
    rw [← OAI.CubicFirstMoment.normNat_cast, hzn]; exact hpX
  have hsub : ({π, conjugate π} : Finset 𝔼) ⊆ (primeCutoff X).filter (fun z => normNat z = p) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hmem _ hπ hπn
    · rw [Finset.mem_singleton.mp hz]
      exact hmem _ (OAI.CubicFirstMoment.primaryPrime_conjugate hπ)
        (by rw [OAI.CubicFirstMoment.normNat_conjugate, hπn])
  have heq : ({π, conjugate π} : Finset 𝔼) = (primeCutoff X).filter (fun z => normNat z = p) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [OAI.CubicFirstMoment.primaryPrime_normFiber_card_eq_two hp hmod hpX, Finset.card_pair hne])
  rw [← heq, Finset.sum_pair hne, pair_kummer hπ (hπn ▸ hp), hπn]

theorem split (X : ℝ) (hX : 0 ≤ X) :
    OAI.CubicFirstMoment.primeCutoffSum gaussAtPrime X =
      (∑ p ∈ ratPrimes X, kummer p / (Real.sqrt p : ℂ)) +
        ∑ z ∈ (primeCutoff X).filter (fun z => ¬ (normNat z).Prime), gaussAtPrime z := by
  classical
  rw [OAI.CubicFirstMoment.primeCutoffSum_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not (primeCutoff X) (fun z => (normNat z).Prime)]
  congr 1
  have hmap : ∀ z ∈ (primeCutoff X).filter (fun z => (normNat z).Prime), normNat z ∈ ratPrimes X := by
    intro z hz
    obtain ⟨hz, hzn⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzP, hzX⟩ := OAI.CubicFirstMoment.mem_primeCutoff.mp hz
    refine Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hzn⟩,
      OAI.CubicFirstMoment.primaryPrime_norm_prime_mod_one hzP hzn⟩
    apply (Nat.le_floor_iff hX).mpr
    rwa [OAI.CubicFirstMoment.normNat_cast]
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpp, hpm⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpX, hpp⟩ := Nat.mem_primesLE.mp hpp
  rw [Finset.filter_filter]
  rw [show ((primeCutoff X).filter fun z => (normNat z).Prime ∧ normNat z = p) =
      (primeCutoff X).filter (fun z => normNat z = p) from
    Finset.filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨h ▸ hpp, h⟩⟩]
  exact fiber_sum hpp hpm ((Nat.le_floor_iff hX).mp hpX)

theorem rest_bound (X : ℝ) (hX : 0 ≤ X) :
    ‖∑ z ∈ (primeCutoff X).filter (fun z => ¬ (normNat z).Prime), gaussAtPrime z‖ ≤
      2 * ((Nat.sqrt ⌊X⌋₊ : ℝ) + 1) := by
  classical
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun z hz => OAI.CubicFirstMoment.norm_gaussAtPrime
    (OAI.CubicFirstMoment.mem_primeCutoff.mp (Finset.mem_filter.mp hz).1).1)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast OAI.CubicFirstMoment.primaryPrime_squareNorm_count_le X hX

end GaussSumRational

#print axioms GaussSumRational.split
#print axioms GaussSumRational.rest_bound
