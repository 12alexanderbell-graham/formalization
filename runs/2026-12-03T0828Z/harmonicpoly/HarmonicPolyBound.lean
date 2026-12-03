import Mathlib

/-!
# Harmonic polynomials of degree `≤ k` in `n` variables: rank bound (run 2026-12-03T0828Z)

General tool, absent from Mathlib. A real polynomial `p` in `n = m + 1` variables with
`totalDegree p ≤ k` and `∑ i, ∂ᵢ∂ᵢ p = 0` is determined by its coefficients at the exponents `s`
with `s 0 ≤ 1` (the Cauchy data `p(0, x')`, `∂₀p(0, x')`): the harmonic equation read at the
exponent `t` gives `(t₀+2)(t₀+1)·coeff(t + 2e₀) = -∑_{i≠0} (tᵢ+2)(tᵢ+1)·coeff(t + 2eᵢ)`, and the
right side has smaller `x₀`-degree. Those exponents inject into monomials of degree exactly `k` and
exactly `k - 1`, so the space has rank at most `C(n+k-1, k) + C(n+k-2, k-1)`.
-/

namespace HarmonicPolyBound

open MvPolynomial Finset

variable {m : ℕ}

/-- Coefficient of the coordinate Laplacian of `p`. -/
theorem coeff_lap (p : MvPolynomial (Fin (m + 1)) ℝ) (t : Fin (m + 1) →₀ ℕ) :
    (∑ i, pderiv i (pderiv i p)).coeff t =
      ∑ i, p.coeff (t + Finsupp.single i 1 + Finsupp.single i 1) *
        ((((t + Finsupp.single i 1 : Fin (m + 1) →₀ ℕ) i : ℕ) : ℝ) + 1) * ((t i : ℝ) + 1) := by
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_pderiv, coeff_pderiv]

/-- Cauchy-data uniqueness for harmonic polynomials. -/
theorem eq_zero_of_cauchy (p : MvPolynomial (Fin (m + 1)) ℝ) (k : ℕ) (hdeg : p.totalDegree ≤ k)
    (hlap : ∑ i, pderiv i (pderiv i p) = 0)
    (h01 : ∀ s : Fin (m + 1) →₀ ℕ, s 0 ≤ 1 → ∑ i, s i ≤ k → p.coeff s = 0) : p = 0 := by
  have key : ∀ N, ∀ s : Fin (m + 1) →₀ ℕ, s 0 = N → p.coeff s = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro s hsN
      by_cases hs : ∑ i, s i ≤ k
      · by_cases h1 : s 0 ≤ 1
        · exact h01 s h1 hs
        · -- `s = t + 2 e₀`
          set t : Fin (m + 1) →₀ ℕ := s - Finsupp.single 0 1 - Finsupp.single 0 1 with ht
          have hst : s = t + Finsupp.single 0 1 + Finsupp.single 0 1 := by
            ext i
            simp only [ht, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            split_ifs with h
            · subst h; omega
            · omega
          have hL := congrArg (fun q : MvPolynomial (Fin (m + 1)) ℝ => q.coeff t) hlap
          rw [coeff_lap, Fin.sum_univ_succ] at hL
          simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hL
          have hrest : ∀ j : Fin m,
              p.coeff (t + Finsupp.single j.succ 1 + Finsupp.single j.succ 1) = 0 := by
            intro j
            refine ih (t 0) ?_ _ ?_
            · have : s 0 = t 0 + 2 := by
                rw [hst]; simp
              omega
            · simp [(Fin.succ_ne_zero j).symm]
          simp only [hrest, zero_mul, Finset.sum_const_zero, add_zero] at hL
          rw [← hst] at hL
          have hpos : ((((t + Finsupp.single 0 1 : Fin (m + 1) →₀ ℕ) 0 : ℕ) : ℝ) + 1) * ((t 0 : ℝ) + 1) ≠ 0 := by
            positivity
          rw [mul_assoc] at hL
          exact (mul_eq_zero.1 hL).resolve_right hpos
      · by_contra hne
        have := le_totalDegree (mem_support_iff.2 hne)
        rw [Finsupp.sum_fintype _ _ (by simp)] at this
        omega
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [key _ s rfl]
  simp

/-- The coordinate Laplacian as a linear map. -/
noncomputable def lapL : MvPolynomial (Fin (m + 1)) ℝ →ₗ[ℝ] MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem lapL_apply (p : MvPolynomial (Fin (m + 1)) ℝ) :
    lapL p = ∑ i, pderiv i (pderiv i p) := by
  simp [lapL, LinearMap.sum_apply]

/-- Harmonic polynomials of degree `≤ k`, as a submodule. -/
noncomputable def harm (m k : ℕ) : Submodule ℝ (MvPolynomial (Fin (m + 1)) ℝ) :=
  restrictTotalDegree (Fin (m + 1)) ℝ k ⊓ LinearMap.ker lapL

theorem mem_harm {k : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ} :
    p ∈ harm m k ↔ p.totalDegree ≤ k ∧ ∑ i, pderiv i (pderiv i p) = 0 := by
  simp [harm, mem_restrictTotalDegree, lapL_apply]

/-- Monomials of degree exactly `d`. -/
noncomputable abbrev A (m d : ℕ) : Finset (Fin (m + 1) →₀ ℕ) :=
  (univ : Finset (Fin (m + 1))).finsuppAntidiag d

/-- Coefficients at the Cauchy-data exponents, indexed by monomials of degree `k` and `k - 1`. -/
noncomputable def L (m k : ℕ) :
    MvPolynomial (Fin (m + 1)) ℝ →ₗ[ℝ] (A m k → ℝ) × (A m (k - 1) → ℝ) :=
  LinearMap.prod (LinearMap.pi fun a => lcoeff ℝ (Finsupp.update a.1 0 0))
    (LinearMap.pi fun b => lcoeff ℝ (Finsupp.update b.1 0 1))

theorem sum_update (s : Fin (m + 1) →₀ ℕ) (c : ℕ) :
    ∑ i, (Finsupp.update s 0 c) i = c + ∑ j : Fin m, s j.succ := by
  rw [Fin.sum_univ_succ]
  simp [Finsupp.update_apply, Fin.succ_ne_zero]

theorem L_injOn {k : ℕ} (hk : 1 ≤ k) {p : MvPolynomial (Fin (m + 1)) ℝ} (hp : p ∈ harm m k)
    (hL : L m k p = 0) : p = 0 := by
  rw [mem_harm] at hp
  refine eq_zero_of_cauchy p k hp.1 hp.2 fun s h1 hs => ?_
  have hsum : ∑ i, s i = s 0 + ∑ j : Fin m, s j.succ := Fin.sum_univ_succ _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h0
  · let a := Finsupp.update s 0 (k - ∑ i, s i)
    have ha : a ∈ A m k := by
      rw [mem_finsuppAntidiag]
      refine ⟨?_, by simp⟩
      have := sum_update s (k - ∑ i, s i)
      simp only [a] at this ⊢
      omega
    have h : p.coeff (Finsupp.update a 0 0) = 0 := congrArg (fun f => f.1 ⟨a, ha⟩) hL
    have he : Finsupp.update a 0 0 = s := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [h0]
      · simp [a, Finsupp.update_apply, hi]
    rwa [he] at h
  · let b := Finsupp.update s 0 (k - ∑ i, s i)
    have hb : b ∈ A m (k - 1) := by
      rw [mem_finsuppAntidiag]
      refine ⟨?_, by simp⟩
      have := sum_update s (k - ∑ i, s i)
      simp only [b] at this ⊢
      omega
    have h : p.coeff (Finsupp.update b 0 1) = 0 := congrArg (fun f => f.2 ⟨b, hb⟩) hL
    have he : Finsupp.update b 0 1 = s := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [h0]
      · simp [b, Finsupp.update_apply, hi]
    rwa [he] at h

/-- **Rank bound.** The span of any set of harmonic polynomials of degree `≤ k` in `n ≥ 1`
variables has rank at most `C(n+k-1, k) + C(n+k-2, k-1)`. -/
theorem rank_span_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (S : Set (MvPolynomial (Fin n) ℝ))
    (hS : ∀ p ∈ S, p.totalDegree ≤ k ∧ ∑ i, pderiv i (pderiv i p) = 0) :
    Module.rank ℝ (Submodule.span ℝ S) ≤
      (((n + k - 1).choose k + (n + k - 2).choose (k - 1) : ℕ) : Cardinal) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hle : Submodule.span ℝ S ≤ harm m k :=
    Submodule.span_le.2 fun p hp => mem_harm.2 (hS p hp)
  have hinj : Function.Injective ((L m k).comp (Submodule.span ℝ S).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    exact Subtype.ext (L_injOn hk (hle p.2) hp)
  refine (LinearMap.rank_le_of_injective _ hinj).trans (le_of_eq ?_)
  rw [rank_prod', rank_fun', rank_fun', Fintype.card_coe, Fintype.card_coe,
    card_finsuppAntidiag_nat_eq_choose, card_finsuppAntidiag_nat_eq_choose, card_univ,
    Fintype.card_fin]
  have : m + 1 + (k - 1) - 1 = m + 1 + k - 2 := by omega
  rw [this]
  push_cast
  rfl

end HarmonicPolyBound
#print axioms HarmonicPolyBound.rank_span_le
