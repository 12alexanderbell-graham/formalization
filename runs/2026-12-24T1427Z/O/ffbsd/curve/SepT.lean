import Mathlib

/-!
# A separating transcendental of a global function field (general tool, Mathlib only)

Run 2026-12-24T1427Z, step (a) of the curve-model route (`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`).
-/

namespace FFCurveFin

open IntermediateField Polynomial

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]

theorem essFiniteType_ff : Algebra.EssFiniteType k K := by
  have : Algebra.EssFiniteType k[X] (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors k[X])
  have : Algebra.EssFiniteType k (RatFunc k) := Algebra.EssFiniteType.comp k k[X] (RatFunc k)
  exact Algebra.EssFiniteType.comp k (RatFunc k) K

theorem isTranscendenceBasis_X :
    IsTranscendenceBasis k (fun _ : Unit => algebraMap (RatFunc k) K RatFunc.X) := by
  have h1 := IsTranscendenceBasis.polynomial Unit k
  have : Algebra.IsAlgebraic k[X] (RatFunc k) := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors k[X])
  have h2 := h1.algebraMap_comp (A := RatFunc k)
  have h3 := h2.algebraMap_comp (A := K)
  convert h3 using 1
  ext
  simp [RatFunc.algebraMap_X]

/-- **A separating transcendental.** A finite extension `K` of `k(X)` over a finite field `k` has an element `t`,
transcendental over `k`, such that `K / k(t)` is finite and separable (for any `k(X)`-algebra structure on `K`; the
given `X` itself need not be separating). -/
theorem exists_sepT [Finite k] :
    ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K ∧ Algebra.IsSeparable k⟮t⟯ K := by
  have := essFiniteType_ff k K
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hc := hs.lift_cardinalMk_eq (isTranscendenceBasis_X k K)
  have hcard : s.card = 1 := by
    simpa using hc
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
  have htr : Transcendental k t := hs.1.transcendental ⟨t, by simp⟩
  rw [Finset.coe_singleton] at hsep
  have halg : Algebra.IsAlgebraic k⟮t⟯ K := by
    have := hs.isAlgebraic_field
    convert this using 3 <;> simp
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact ⟨t, htr, Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep⟩

end FFCurveFin
