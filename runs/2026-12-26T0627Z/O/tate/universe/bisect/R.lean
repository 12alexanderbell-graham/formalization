import Readings.TateB

universe u uR uE uE'
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksR.txt" .append
  h.putStrLn s

namespace G
variable {R : Type uR} [CommRing R] {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  {E' : ℕ → Type uE'} [∀ n, AddCommGroup (E' n)] [∀ n, Module R (E' n)]
  {p : Submodule R (∀ n, E n)} {p' : Submodule R (∀ n, E' n)}
theorem app (Ψ : p ≃ₗ[R] p') (x : p) : Ψ x = Ψ x := rfl
set_option pp.explicit true in
#print app
end G

#eval mk "start"
theorem w1 {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime]
    {k₁ : Type} [Field k₁] {X₁ : Scheme.{0}} (f₁ : X₁ ⟶ Spec (.of k₁)) (K₁ : Type)
    [Field K₁] [Algebra k₁ K₁]
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₁ K₁) ℓ)
    (x : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) : Ψ x = Ψ x :=
  G.app Ψ x
#eval mk "w1 app"
