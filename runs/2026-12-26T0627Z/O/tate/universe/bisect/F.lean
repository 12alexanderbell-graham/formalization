import Readings.TateB
import Closure.TateClaimTransportPi

universe u uR uE uP
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksF.txt" .append
  h.putStrLn s

namespace G
variable {R : Type uR} [CommRing R] {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  (P : Type uP) [AddCommGroup P] (p : Submodule R (∀ n, E n))
abbrev AZC : AddZeroClass p := inferInstance
abbrev HOM := P →+ p
end G

#eval mk "start"
variable {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0)

set_option pp.explicit true
set_option pp.proofs false
set_option pp.deepTerms true
#check @ReaderTateB.cl
set_option pp.explicit false
theorem e4 : (inferInstance : AddZeroClass (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ)) =
    G.AZC (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) := rfl
#eval mk "e4 AZC"
theorem e5 : (ReaderTateB.Pic X₀ →+ ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) =
    G.HOM (R := ℤ_[ℓ]) (ReaderTateB.Pic X₀) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) := rfl
#eval mk "e5 HOM"
theorem e6 : HEq (ReaderTateB.cl f₀ K₀ ℓ hℓ₀) ((ReaderTateB.cl f₀ K₀ ℓ hℓ₀ : G.HOM (R := ℤ_[ℓ]) (ReaderTateB.Pic X₀) (ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ))) := HEq.rfl
#eval mk "e6 cl as HOM"
