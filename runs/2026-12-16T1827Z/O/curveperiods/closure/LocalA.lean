import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodSubspace
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Reader A's finite places against the frozen ones (run 2026-12-16T1827Z, row O175, claim 5)

Reader A gives a finite place `v` of `K` by an embedding `σ : K →+* ℚ̄_q` that induces it
(`Induces K v σ`: `‖σ x‖ < 1 ↔ x ∈ v` on `𝓞 K`) and normalizes `|·|` at `v` by
`finLocalDeg K σ = [ℚ_q(σ K) : ℚ_q]`. The frozen statement uses `primeBelow v`, `finiteAbs v` and
`localDegree v = e·f`. This module proves they agree, using OpenAI's own place library
(`OAI.NumberTheory.Transcendence.Arith.Place.Padic`: `PPlace.ofHom`, `abv_ofHom`, `FinPlace.abv_pow_deg`,
`FinPlace.abv_lt_one_iff`, `PPlace.extension`, `PPlace.finrank` = the local degree formula
`[K_v : ℚ_p] = e·f`, which Mathlib does not have).
-/

namespace TargetO.CurveLocalA

open NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.CurvePeriods (primeBelow localDegree finiteAbs)

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith in
/-- The OAI place of `σ` is `v`. -/
theorem ofHom_val_eq (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes)
    (σ : K →+* PadicAlgCl (q : ℕ)) (h : ReaderCurveA.Induces K v σ) :
    (PPlace.ofHom (q : ℕ) σ).val = v := by
  apply HeightOneSpectrum.ext
  ext x
  rw [← FinPlace.abv_lt_one_iff, PPlace.abv_ofHom, h]

theorem induces_prime (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes)
    (σ : K →+* PadicAlgCl (q : ℕ)) (h : ReaderCurveA.Induces K v σ) : q = primeBelow v := by
  have hP := ofHom_val_eq v q σ h
  have hq := (OAI.NumberTheory.Transcendence.Arith.PPlace.ofHom (q : ℕ) σ).property
  rw [hP] at hq
  exact Subtype.ext hq.symm

theorem induces_norm (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes)
    (σ : K →+* PadicAlgCl (q : ℕ)) (h : ReaderCurveA.Induces K v σ) (x : K) :
    ‖σ x‖ = finiteAbs v x := by
  rw [← OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom (q : ℕ) σ x, ofHom_val_eq v q σ h]
  rfl

theorem induces_deg (v : HeightOneSpectrum (𝓞 K)) (q : Nat.Primes)
    (σ : K →+* PadicAlgCl (q : ℕ)) (h : ReaderCurveA.Induces K v σ) :
    ReaderCurveA.finLocalDeg K σ = localDegree v := by
  open OAI.NumberTheory.Transcendence.Arith in
  set P := PPlace.ofHom (q : ℕ) σ with hPdef
  have hP : P.val = v := ofHom_val_eq v q σ h
  let τ := P.extension σ rfl
  let E := IntermediateField.adjoin ℚ_[q] (Set.range σ)
  have hle : E ≤ τ.fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K _ x, P.extension_apply σ rfl x⟩
  let e := AlgEquiv.ofInjectiveField τ
  have : FiniteDimensional ℚ_[q] τ.range := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : FiniteDimensional ℚ_[q] τ.fieldRange := this
  have : FiniteDimensional ℚ_[q] E :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have hcl : IsClosed (E : Set (PadicAlgCl (q : ℕ))) :=
    Submodule.closed_of_finiteDimensional (E.toSubalgebra.toSubmodule)
  have hge : τ.fieldRange ≤ E := by
    rintro _ ⟨y, rfl⟩
    refine P.place.denseRange_algebraMap.induction_on (p := fun y => τ y ∈ E) y
      (hcl.preimage (P.continuous_algHom τ)) ?_
    intro x
    change P.extension σ rfl (algebraMap K _ x) ∈ E
    rw [P.extension_apply σ rfl x]
    exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  have heq : E = τ.fieldRange := le_antisymm hle hge
  change Module.finrank ℚ_[q] E = _
  rw [heq]
  change Module.finrank ℚ_[q] τ.range = _
  rw [← e.toLinearEquiv.finrank_eq, P.finrank, hP]
  rfl

end TargetO.CurveLocalA

#print axioms TargetO.CurveLocalA.induces_prime
#print axioms TargetO.CurveLocalA.induces_norm
#print axioms TargetO.CurveLocalA.induces_deg
