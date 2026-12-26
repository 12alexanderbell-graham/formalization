import Readings.TateB
import Closure.TateClaimTransportPi

universe u uR uE uE'
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksP.txt" .append
  h.putStrLn s

namespace G
variable {R : Type uR} [CommRing R] {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  {E' : ℕ → Type uE'} [∀ n, AddCommGroup (E' n)] [∀ n, Module R (E' n)]
  (p : Submodule R (∀ n, E n)) (p' : Submodule R (∀ n, E' n))
abbrev EQV2 := p ≃ₗ[R] p'
end G

#eval mk "start"
theorem c1 {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0)
    {k₁ : Type} [Field k₁] {X₁ : Scheme.{0}} (f₁ : X₁ ⟶ Spec (.of k₁)) (K₁ : Type)
    [Field K₁] [Algebra k₁ K₁] (hℓ₁ : (ℓ : k₁) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X₁)
    (Ψ : G.EQV2 (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) (ReaderTateB.Tl (ReaderTateB.Xbar f₁ K₁) ℓ)) :
    True := by
  have := TateClaimTransportPi.clZ_comm (R := ℤ_[ℓ]) (cl := ReaderTateB.cl f₀ K₀ ℓ hℓ₀)
    (cl' := ReaderTateB.cl f₁ K₁ ℓ hℓ₁) Φ Ψ
  trivial
#eval mk "c1 Psi generic-typed"
