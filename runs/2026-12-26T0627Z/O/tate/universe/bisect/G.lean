import Readings.TateB
import Closure.TateClaimTransportPi

universe u
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksG.txt" .append
  h.putStrLn s

#eval mk "start"
section
variable {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X₀)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ)

include Φ Ψ hℓ₀ in
theorem a1 : True := by
  have := TateClaimTransportPi.clZ_comm (R := ℤ_[ℓ]) (cl := ReaderTateB.cl f₀ K₀ ℓ hℓ₀)
    (cl' := ReaderTateB.cl f₀ K₀ ℓ hℓ₀) Φ Ψ
  trivial
#eval mk "a1 universe 0 both"

include hℓ₀ in
theorem a2 : True := by
  have := TateClaimTransportPi.clZ_comm (R := ℤ_[ℓ]) (cl := ReaderTateB.cl f₀ K₀ ℓ hℓ₀)
    (cl' := ReaderTateB.cl f₀ K₀ ℓ hℓ₀) (AddEquiv.refl _) (LinearEquiv.refl _ _)
  trivial
#eval mk "a2 refl"
end
