import Readings.TateB

universe u
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksA.txt" .append
  h.putStrLn s

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

#eval mk "start"

theorem t0 (x : ReaderTateB.Pic X) : ReaderTateB.cl f K ℓ hℓ x = ReaderTateB.cl f K ℓ hℓ x := rfl
#eval mk "t0"

set_option debug.skipKernelTC true in
theorem t1s (a : ℤ_[ℓ]) (x : ReaderTateB.Pic X) :
    ReaderTateB.clZ f K ℓ hℓ (a ⊗ₜ x) = a • ReaderTateB.cl f K ℓ hℓ x := by
  simp only [ReaderTateB.clZ, LinearMap.liftBaseChange_tmul]
  rfl
#eval mk "t1s (skip kernel)"

theorem t1 (a : ℤ_[ℓ]) (x : ReaderTateB.Pic X) :
    ReaderTateB.clZ f K ℓ hℓ (a ⊗ₜ x) = a • ReaderTateB.cl f K ℓ hℓ x := by
  simp only [ReaderTateB.clZ, LinearMap.liftBaseChange_tmul]
  rfl
#eval mk "t1"
