import Readings.TateB
import Closure.TateClaimTransportPi

universe u uR uE uP
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksH.txt" .append
  h.putStrLn s

namespace G
variable {R : Type uR} [CommRing R] {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  (P : Type uP) [AddCommGroup P] (p : Submodule R (∀ n, E n))
abbrev ACM : AddCommMonoid p := inferInstance
abbrev AZC : AddZeroClass p := inferInstance
abbrev HOM := P →+ p
abbrev EQV := p ≃ₗ[R] p
end G

#eval mk "start"
variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

theorem e1 : (inferInstance : AddCommMonoid (ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)) =
    G.ACM (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ) := rfl
#eval mk "e1 ACM u"
theorem e3 : (ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ) =
    G.EQV (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ) := rfl
#eval mk "e3 EQV u"
theorem e4 : (inferInstance : AddZeroClass (ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)) =
    G.AZC (R := ℤ_[ℓ]) (ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ) := rfl
#eval mk "e4 AZC u"
theorem e5 : (ReaderTateB.Pic X →+ ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ) =
    G.HOM (R := ℤ_[ℓ]) (ReaderTateB.Pic X) (ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ) := rfl
#eval mk "e5 HOM u"
include hℓ in
theorem a3 : True := by
  have := TateClaimTransportPi.clZ_comm (R := ℤ_[ℓ]) (cl := ReaderTateB.cl f K ℓ hℓ)
    (cl' := ReaderTateB.cl f K ℓ hℓ) (AddEquiv.refl _) (LinearEquiv.refl _ _)
  trivial
#eval mk "a3 universe u refl"
