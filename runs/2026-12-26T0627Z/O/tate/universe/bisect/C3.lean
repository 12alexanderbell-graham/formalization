import Readings.TateB
import Closure.TateClaimTransportPi

universe u
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksC3.txt" .append
  h.putStrLn s

#eval mk "start"
variable {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))


set_option debug.skipKernelTC true in
include Φ Ψ hℓ₀ hℓ in
theorem t1s : True := by
  have := TateClaimTransportPi.clZ_comm (R := ℤ_[ℓ]) (cl := ReaderTateB.cl f₀ K₀ ℓ hℓ₀)
    (cl' := ReaderTateB.cl f K ℓ hℓ) Φ Ψ
  trivial
#eval mk "t1s skip"

include Φ Ψ hℓ₀ hℓ in
theorem t1k : True := by
  have := TateClaimTransportPi.clZ_comm (R := ℤ_[ℓ]) (cl := ReaderTateB.cl f₀ K₀ ℓ hℓ₀)
    (cl' := ReaderTateB.cl f K ℓ hℓ) Φ Ψ
  trivial
#eval mk "t1k kernel"
