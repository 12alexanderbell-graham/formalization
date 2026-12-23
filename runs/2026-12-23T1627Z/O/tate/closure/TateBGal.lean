import OAI.ArithmeticGeometry.FunctionField.TateForDivisors
import Readings.TateB

/-!
# O176 TateDivisorsSurface, reader B: the Galois maps on `X_Ω` agree (run 2026-12-23T1627Z)

Piece (c)(v) of the closure plan (`STATE.md` step 1, run 2026-12-23T1427Z). At universe 0.

OpenAI's `galMap f σ = pullback.map … (𝟙 X) (Spec.map σ) (𝟙 _)` on `bar f Ω` and reader B's
`conj f Ω σ = pullback.lift (fst) (snd ≫ Spec.map σ)` on `Xbar f Ω` are the same morphism of schemes (the two base
changes `bar f Ω`, `Xbar f Ω` are the same pullback, by `rfl`).
-/

open CategoryTheory Limits AlgebraicGeometry
open OAI.ArithmeticGeometry.FunctionField

namespace TateBGal

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (Ω : Type) [Field Ω] [Algebra k Ω]

/-- The two geometric base changes are the same scheme. -/
example : bar f Ω = ReaderTateB.Xbar f Ω := rfl

/-- **OpenAI's Galois map is reader B's `conj`.** -/
theorem galMap_eq (σ : Ω ≃ₐ[k] Ω) : galMap f σ = ReaderTateB.conj f Ω σ := by
  apply pullback.hom_ext
  · simp [galMap, ReaderTateB.conj, pullback.map]
  · simp [galMap, ReaderTateB.conj, pullback.map]

/-- And OpenAI's geometric Frobenius is one of reader B's `σ`. -/
theorem galMap_geometric [Finite k] [IsAlgClosure k Ω] :
    galMap f (geometric k Ω) = ReaderTateB.conj f Ω (geometric k Ω) :=
  galMap_eq f Ω _

end TateBGal
