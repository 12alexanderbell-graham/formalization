import Readings.TateB
import Closure.TateClaimTransportPi

universe u
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksQ.txt" .append
  h.putStrLn s

#eval mk "start"
theorem v2 {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0)
    {k₁ : Type} [Field k₁] {X₁ : Scheme.{0}} (f₁ : X₁ ⟶ Spec (.of k₁)) (K₁ : Type)
    [Field K₁] [Algebra k₁ K₁] (hℓ₁ : (ℓ : k₁) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X₁)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₁ K₁) ℓ)
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f₁ K₁ ℓ hℓ₁ (Φ x))
    (t : ℤ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X₀) :
    Ψ (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀ t) =
      ReaderTateB.clZ f₁ K₁ ℓ hℓ₁ (Φ.toIntLinearEquiv.baseChange ℤ ℤ_[ℓ] _ _ t) :=
  TateClaimTransportPi.clZ_comm Φ Ψ hcl t
#eval mk "v2 exact clZ_comm"
