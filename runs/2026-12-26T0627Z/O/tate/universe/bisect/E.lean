import Readings.TateB
import Closure.TateClaimTransportPi

universe u uR uE
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksE.txt" .append
  h.putStrLn s

namespace G
variable {R : Type uR} [CommRing R] {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  (p : Submodule R (∀ n, E n))
abbrev ACM : AddCommMonoid p := inferInstance
abbrev MOD : Module R p := inferInstance
abbrev EQV := p ≃ₗ[R] p
end G

#eval mk "start"
variable {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime]

set_option pp.explicit true
set_option pp.proofs false
set_option pp.deepTerms true
#check (inferInstance : AddCommMonoid (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ))
#check G.ACM (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ)
#check (inferInstance : Module ℤ_[ℓ] (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ))
#check G.MOD (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ)
set_option pp.explicit false

theorem e1 : (inferInstance : AddCommMonoid (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ)) =
    G.ACM (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) := rfl
#eval mk "e1 ACM"
theorem e2 : HEq (inferInstance : Module ℤ_[ℓ] (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ))
    (G.MOD (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ)) := HEq.rfl
#eval mk "e2 MOD"
theorem e3 : (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) =
    G.EQV (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) := rfl
#eval mk "e3 EQV"
