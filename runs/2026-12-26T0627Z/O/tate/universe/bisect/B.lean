import Readings.TateB

universe u uR uS uP uE
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksB.txt" .append
  h.putStrLn s

namespace G
variable {R : Type uR} [CommRing R] {P : Type uP} [AddCommGroup P]
  {E : ℕ → Type uE} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)] {p : Submodule R (∀ n, E n)}

noncomputable abbrev clZ (cl : P →+ p) : R ⊗[ℤ] P →ₗ[R] p :=
  LinearMap.liftBaseChange R cl.toIntLinearMap
end G

#eval mk "start"
variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

theorem tK : ReaderTateB.clZ f K ℓ hℓ = G.clZ (R := ℤ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ) := rfl
#eval mk "tK (kernel) done"
