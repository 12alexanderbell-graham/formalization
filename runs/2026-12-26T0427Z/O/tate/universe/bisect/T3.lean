import Readings.TateB
import Closure.TateClaimTransport

universe u
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

set_option pp.explicit true
set_option pp.proofs false
#check (inferInstance : AddCommGroup (ReaderTateB.Pic X))
#check @ReaderTateB.clZ.{u}
#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "T3 printed"
set_option pp.explicit false

set_option debug.skipKernelTC true in
theorem tS (h₀ : Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ τ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ τ a = a}) :
    Set.range (TateClaimTransport.clZ (R := ℤ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ)) =
      {a | ∀ τ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ τ a = a} := h₀
#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "T3 tS (skip kernel) done"

theorem tK (h₀ : Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ τ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ τ a = a}) :
    Set.range (TateClaimTransport.clZ (R := ℤ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ)) =
      {a | ∀ τ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ τ a = a} := h₀
#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marks.txt" .append
  h.putStrLn "T3 tK (kernel) done"
