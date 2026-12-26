import Readings.TateB
import Closure.TateClaimTransport

universe u
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

set_option pp.explicit true
set_option pp.proofs false
#print ReaderTateB.clZ
#check (TateClaimTransport.clZ (R := ℤ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ))
