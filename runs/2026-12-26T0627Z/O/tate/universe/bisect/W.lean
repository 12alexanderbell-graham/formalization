import Readings.TateB
import Closure.TateClaimTransportPi

universe u uR uE uP
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksW.txt" .append
  h.putStrLn s

namespace G1
variable {R : Type uR} [CommRing R] {P : Type uP} [AddCommGroup P]
  {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {p : Submodule R (∀ n, E n)}
/-- One object only: `clZ cl (a ⊗ₜ x) = a • cl x`. -/
theorem tmul (cl : P →+ p) (a : R) (x : P) : TateClaimTransportPi.clZ cl (a ⊗ₜ x) = a • cl x := by
  simp [TateClaimTransportPi.clZ]
end G1

#eval mk "start"
theorem s1 {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (a : ℤ_[ℓ]) (x : ReaderTateB.Pic X) :
    ReaderTateB.clZ f K ℓ hℓ (a ⊗ₜ x) = a • ReaderTateB.cl f K ℓ hℓ x :=
  G1.tmul (ReaderTateB.cl f K ℓ hℓ) a x
#eval mk "s1 single-object tmul instantiated"

theorem s2 {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0)
    {k₁ : Type} [Field k₁] {X₁ : Scheme.{0}} (f₁ : X₁ ⟶ Spec (.of k₁)) (K₁ : Type)
    [Field K₁] [Algebra k₁ K₁] (hℓ₁ : (ℓ : k₁) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X₁)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₁ K₁) ℓ)
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f₁ K₁ ℓ hℓ₁ (Φ x)) (a : ℤ_[ℓ])
    (x : ReaderTateB.Pic X₀) :
    Ψ (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀ (a ⊗ₜ x)) = ReaderTateB.clZ f₁ K₁ ℓ hℓ₁ (a ⊗ₜ Φ x) := by
  rw [G1.tmul (ReaderTateB.cl f₀ K₀ ℓ hℓ₀) a x, G1.tmul (ReaderTateB.cl f₁ K₁ ℓ hℓ₁) a (Φ x), map_smul, hcl]
#eval mk "s2 two objects, tmul case by single-object lemmas"
