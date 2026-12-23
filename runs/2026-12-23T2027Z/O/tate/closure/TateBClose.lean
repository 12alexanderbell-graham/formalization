import OAI.AlgebraicGeometry.FunctionFieldBSD.Comparator
import Closure.TateBCycleQ
import Closure.TateBInv

/-!
# O176 TateDivisorsSurface, reader B: both reading claims from OpenAI's theorem, given the surface hypotheses
(run 2026-12-23T2027Z)

The composing module of the closure plan. At universe 0.

For every `T : Kummer P ℓ` and every `(X, f, Ω)` at which OpenAI's conclusion holds (`hZ`, `hQ`: range of `cycleZ`,
`cycleQ` = invariants of the geometric Frobenius), reader B's claims hold EXACTLY as reader B states them
(`integral_of`, `rational_of`): `⊇` by `TateBCycle.integral_supset` / `TateBCycleQ.rational_supset`, `⊆` by
`TateBInv.gal_clZ` / `gal_clQ` (reader B's cycle classes are fixed by every `σ`).

From OpenAI's frozen theorems (`Comparator.tate_divisors_surface_integral`, `Comparator.tate_divisors_surface`, as
proved in OpenAI's library): **`closure_integral`, `closure_rational`**: reader B's two claims at universe 0, for
every `X, f` with reader B's hypotheses (`SmoothOfRelativeDimension 2 f`, `IsProjectiveOver f`), GIVEN two named
bridges that are not proved here:
* `hP : Projective f` (OpenAI's `Projective`: a closed immersion `prod.lift f g` into `Spec k × Proj ℤ[x_ι]`);
* `hD : Order.krullDim X ≤ 2`.
`Smooth f` comes from Mathlib (`SmoothOfRelativeDimension.smooth`). So both reading claims are now CONDITIONAL on
piece (d) only (and on universe 0: reader B states every universe).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
open OAI.ArithmeticGeometry.FunctionField

namespace TateBClose

noncomputable section

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω]
  [Algebra k Ω] [IsAlgClosure k Ω] {P : Picard} {ℓ : ℕ} [Fact ℓ.Prime] (T : Kummer P ℓ) (hℓ : (ℓ : k) ≠ 0)

/-- Reader B's integral claim at `(X, f, Ω)` from OpenAI's integral conclusion there. -/
theorem integral_of (hZ : Set.range (cycleZ f Ω T hℓ) = {x | T.pullZ (galMap f (geometric k Ω)) x = x}) :
    Set.range (ReaderTateB.clZ f Ω ℓ hℓ) = {a | ∀ σ : Ω ≃ₐ[k] Ω, ReaderTateB.gal f Ω ℓ σ a = a} := by
  ext a
  constructor
  · rintro ⟨t, rfl⟩ σ
    exact TateBInv.gal_clZ f Ω ℓ hℓ σ t
  · intro ha
    exact TateBCycle.integral_supset f Ω T hℓ hZ a ha

/-- Reader B's rational claim at `(X, f, Ω)` from OpenAI's rational conclusion there. -/
theorem rational_of (hQ : Set.range (cycleQ f Ω T hℓ) = {x | T.pullQ (galMap f (geometric k Ω)) x = x}) :
    Set.range (ReaderTateB.clQ f Ω ℓ hℓ) =
      {v | ∀ σ : Ω ≃ₐ[k] Ω, (ReaderTateB.gal f Ω ℓ σ).baseChange ℚ_[ℓ] v = v} := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩ σ
    exact TateBInv.gal_clQ f Ω ℓ hℓ σ t
  · intro hv
    exact TateBCycleQ.rational_supset f Ω T hℓ hQ v hv

end

/-- **Reader B's integral claim (universe 0), from OpenAI's frozen integral theorem, given `Projective f` and
`krullDim X ≤ 2`.** -/
theorem closure_integral
    (k : Type) [Field k] [Finite k]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] (_hf : ReaderTateB.IsProjectiveOver f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosure k K]
    (hP : Projective f) (hD : Order.krullDim X ≤ 2) :
    Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a} := by
  obtain ⟨P, hPl⟩ := Comparator.tate_divisors_surface_integral
  obtain ⟨T, hT⟩ := hPl ℓ
  haveI : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  exact integral_of f K T hℓ (hT k X f hP hD K hℓ)

/-- **Reader B's rational claim (universe 0), from OpenAI's frozen rational theorem, given `Projective f` and
`krullDim X ≤ 2`.** -/
theorem closure_rational
    (k : Type) [Field k] [Finite k]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] (_hf : ReaderTateB.IsProjectiveOver f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosure k K]
    (hP : Projective f) (hD : Order.krullDim X ≤ 2) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} := by
  obtain ⟨P, hPl⟩ := Comparator.tate_divisors_surface
  obtain ⟨T, hT⟩ := hPl ℓ
  haveI : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  exact rational_of f K T hℓ (hT k X f hP hD K hℓ)

/-- **Named bridge (OPEN), piece (d)**: reader B's surface hypotheses give OpenAI's (`Smooth f` is Mathlib's
`SmoothOfRelativeDimension.smooth`, so only these two remain). -/
def SurfaceBridge : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f],
    ReaderTateB.IsProjectiveOver f → Projective f ∧ Order.krullDim X ≤ 2

/-- **Reader B's integral claim at universe 0, CONDITIONAL on `SurfaceBridge` only.** -/
theorem closure_B_integral (hb : SurfaceBridge) :
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
      [SmoothOfRelativeDimension 2 f] (hf : ReaderTateB.IsProjectiveOver f)
      (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
      (K : Type) [Field K] [Algebra k K] [IsAlgClosure k K],
      Set.range (ReaderTateB.clZ f K ℓ hℓ) = { a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a } := by
  intro k _ _ X f _ hf ℓ _ hℓ K _ _ _
  obtain ⟨hP, hD⟩ := hb k X f hf
  exact closure_integral k X f hf ℓ hℓ K hP hD

/-- **Reader B's rational claim at universe 0, CONDITIONAL on `SurfaceBridge` only.** -/
theorem closure_B_rational (hb : SurfaceBridge) :
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
      [SmoothOfRelativeDimension 2 f] (hf : ReaderTateB.IsProjectiveOver f)
      (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
      (K : Type) [Field K] [Algebra k K] [IsAlgClosure k K],
      Set.range (ReaderTateB.clQ f K ℓ hℓ) =
        { v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v } := by
  intro k _ _ X f _ hf ℓ _ hℓ K _ _ _
  obtain ⟨hP, hD⟩ := hb k X f hf
  exact closure_rational k X f hf ℓ hℓ K hP hD

end TateBClose
