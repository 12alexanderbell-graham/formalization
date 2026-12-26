import Readings.TateB
import Closure.TateClaimTransportPi

universe u uR uE uE' uP uP'
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksU.txt" .append
  h.putStrLn s

namespace G
variable {R : Type uR} [CommRing R] {P : Type uP} [AddCommGroup P] {P' : Type uP'} [AddCommGroup P']
  {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  {E' : ℕ → Type uE'} [∀ n, AddCommGroup (E' n)] [∀ n, Module R (E' n)]
  {p : Submodule R (∀ n, E n)} {p' : Submodule R (∀ n, E' n)}
abbrev HCL (Φ : P ≃+ P') (Ψ : p ≃ₗ[R] p') (cl : P →+ p) (cl' : P' →+ p') : Prop := ∀ x, Ψ (cl x) = cl' (Φ x)
abbrev BC (Φ : P ≃+ P') : R ⊗[ℤ] P ≃ₗ[R] R ⊗[ℤ] P' := Φ.toIntLinearEquiv.baseChange ℤ R _ _
end G

#eval mk "start"
variable {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0)
    {k₁ : Type} [Field k₁] {X₁ : Scheme.{0}} (f₁ : X₁ ⟶ Spec (.of k₁)) (K₁ : Type)
    [Field K₁] [Algebra k₁ K₁] (hℓ₁ : (ℓ : k₁) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X₁)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₁ K₁) ℓ)

theorem u1 : (Φ.toIntLinearEquiv.baseChange ℤ ℤ_[ℓ] _ _) = G.BC (R := ℤ_[ℓ]) Φ := rfl
#eval mk "u1 BC"
include hℓ₀ hℓ₁ in
theorem u2 : (∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f₁ K₁ ℓ hℓ₁ (Φ x)) =
    G.HCL Φ Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀) (ReaderTateB.cl f₁ K₁ ℓ hℓ₁) := rfl
#eval mk "u2 HCL"
theorem u3 (t : ℤ_[ℓ] ⊗[ℤ] ReaderTateB.Pic X₀) :
    Ψ (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀ t) = Ψ (TateClaimTransportPi.clZ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀) t) := rfl
#eval mk "u3 Psi clZ"
