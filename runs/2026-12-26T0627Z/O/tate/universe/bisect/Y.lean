import Readings.TateB
import Closure.TateClaimTransportPi

universe u uR uS uP uE
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksY.txt" .append
  h.putStrLn s

theorem tmulQ {R : Type uR} [CommRing R] {S : Type uS} [CommRing S] [Algebra R S] {P : Type uP} [AddCommGroup P]
    {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {p : Submodule R (∀ n, E n)}
    (cl : P →+ p) (a : S) (x : P) :
    TateClaimTransportPi.clQ (R := R) cl (a ⊗ₜ x) = a • ((1 : S) ⊗ₜ[R] cl x) := by
  simp [TateClaimTransportPi.clQ]
#eval mk "tmulQ"

set_option maxHeartbeats 800000 in
theorem clQ_tmul {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (a : ℚ_[ℓ]) (x : ReaderTateB.Pic X) :
    ReaderTateB.clQ f K ℓ hℓ (a ⊗ₜ x) = a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] ReaderTateB.cl f K ℓ hℓ x) :=
  tmulQ (R := ℤ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ) a x
#eval mk "clQ_tmul"
