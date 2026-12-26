import Readings.TateB

universe u uR uA uM uN
open CategoryTheory Limits AlgebraicGeometry TensorProduct

def mk (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksD.txt" .append
  h.putStrLn s

/-- General: a linear equivalence intertwining two endomorphisms intertwines their base changes. -/
theorem bc_comm {R : Type uR} [CommSemiring R] {A : Type uA} [CommSemiring A] [Algebra R A]
    {M : Type uM} [AddCommMonoid M] [Module R M] {N : Type uN} [AddCommMonoid N] [Module R N]
    (Ψ : M ≃ₗ[R] N) (g : M →ₗ[R] M) (g' : N →ₗ[R] N) (hg : ∀ a, Ψ (g a) = g' (Ψ a)) (v : A ⊗[R] M) :
    Ψ.baseChange R A M N (g.baseChange A v) = g'.baseChange A (Ψ.baseChange R A M N v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul,
      LinearMap.baseChange_tmul, hg]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
#eval mk "bc_comm"

theorem gal_comm_bc {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime]
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (τ : K₀ ≃ₐ[k₀] K₀) (v : ℚ_[ℓ] ⊗[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) :
    Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ ((ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ] v) =
      (ReaderTateB.gal f K ℓ (β τ)).baseChange ℚ_[ℓ] (Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ v) :=
  bc_comm Ψ (ReaderTateB.gal f₀ K₀ ℓ τ) (ReaderTateB.gal f K ℓ (β τ)) (hg τ) v
#eval mk "gal_comm_bc"

theorem gal_comm_bc2 {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime]
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (τ : K₀ ≃ₐ[k₀] K₀) (v : ℚ_[ℓ] ⊗[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ) :
    Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ ((ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ] v) =
      (ReaderTateB.gal f K ℓ (β τ)).baseChange ℚ_[ℓ] (Ψ.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ v) := by
  have key : Ψ.toLinearMap ∘ₗ ReaderTateB.gal f₀ K₀ ℓ τ = ReaderTateB.gal f K ℓ (β τ) ∘ₗ Ψ.toLinearMap :=
    LinearMap.ext (hg τ)
  have h2 := congrArg (fun g => LinearMap.baseChange ℚ_[ℓ] g v) key
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at h2
  exact h2
#eval mk "gal_comm_bc2"

#print axioms gal_comm_bc
#print axioms gal_comm_bc2
