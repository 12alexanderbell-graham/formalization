import Readings.TateB
import Closure.TateClaimTransportPi

/-!
# Reader B's two Tate claims move along `(Φ, Ψ, β)` (run 2026-12-26T0627Z)

Over variable surfaces and fields, from the general `TateClaimTransportPi.integral_iff`, `rational_iff`, which are
stated at the shape of reader B's `Tl` (a submodule of a product): instantiated here, their statements are reader B's
syntactically (`ReaderTateB.clZ` unfolds to the general `clZ` with the same instances), so the kernel has nothing to
identify. Run 2026-12-26T0427Z's version through `TateClaimTransport` (abstract `[AddCommGroup T]`) was killed for
memory in the kernel (`runs/2026-12-26T0427Z/O/tate/universe/bisect/T3.lean`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace UnivTateBTransport

/-- **Reader B's integral claim moves along `(Φ, Ψ, β)`** (over variable surfaces and fields). -/
theorem integral_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clZ f₀ K₀ ℓ hℓ₀) = {a | ∀ τ : K₀ ≃ₐ[k₀] K₀, ReaderTateB.gal f₀ K₀ ℓ τ a = a}) :
    Set.range (ReaderTateB.clZ f K ℓ hℓ) = {a | ∀ σ : K ≃ₐ[k] K, ReaderTateB.gal f K ℓ σ a = a} := by
  -- Each identification is checked alone (`rfl`, cheap in the kernel: `bisect/B.lean`, `bisect/U.lean`) and then
  -- used by rewriting, so the final `exact` is a syntactic match. Leaving them to definitional unfolding inside
  -- one application was killed for memory (`bisect/Q.lean`), although every piece passes alone.
  have e₀ : ReaderTateB.clZ f₀ K₀ ℓ hℓ₀ = TateClaimTransportPi.clZ (R := ℤ_[ℓ]) (ReaderTateB.cl f₀ K₀ ℓ hℓ₀) := rfl
  have e : ReaderTateB.clZ f K ℓ hℓ = TateClaimTransportPi.clZ (R := ℤ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ) := rfl
  rw [e₀] at h₀
  rw [e]
  exact (TateClaimTransportPi.integral_iff (R := ℤ_[ℓ]) (g := fun τ => ReaderTateB.gal f₀ K₀ ℓ τ)
    (g' := fun σ => ReaderTateB.gal f K ℓ σ) Φ Ψ β hcl hg).1 h₀

/-- **Reader B's rational claim moves along `(Φ, Ψ, β)`** (over variable surfaces and fields). -/
#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksT.txt" .append
  h.putStrLn "integral_transport done"

theorem rational_transport {k₀ : Type} [Field k₀] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of k₀)) (K₀ : Type)
    [Field K₀] [Algebra k₀ K₀] {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ₀ : (ℓ : k₀) ≠ 0) (hℓ : (ℓ : k) ≠ 0)
    (Φ : ReaderTateB.Pic X₀ ≃+ ReaderTateB.Pic X)
    (Ψ : ReaderTateB.Tl (ReaderTateB.Xbar f₀ K₀) ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl (ReaderTateB.Xbar f K) ℓ)
    (β : (K₀ ≃ₐ[k₀] K₀) ≃ (K ≃ₐ[k] K))
    (hcl : ∀ x, Ψ (ReaderTateB.cl f₀ K₀ ℓ hℓ₀ x) = ReaderTateB.cl f K ℓ hℓ (Φ x))
    (hg : ∀ τ a, Ψ (ReaderTateB.gal f₀ K₀ ℓ τ a) = ReaderTateB.gal f K ℓ (β τ) (Ψ a))
    (h₀ : Set.range (ReaderTateB.clQ f₀ K₀ ℓ hℓ₀) =
      {v | ∀ τ : K₀ ≃ₐ[k₀] K₀, (ReaderTateB.gal f₀ K₀ ℓ τ).baseChange ℚ_[ℓ] v = v}) :
    Set.range (ReaderTateB.clQ f K ℓ hℓ) =
      {v | ∀ σ : K ≃ₐ[k] K, (ReaderTateB.gal f K ℓ σ).baseChange ℚ_[ℓ] v = v} := by
  have e₀ : ReaderTateB.clQ f₀ K₀ ℓ hℓ₀ =
      TateClaimTransportPi.clQ (R := ℤ_[ℓ]) (S := ℚ_[ℓ]) (ReaderTateB.cl f₀ K₀ ℓ hℓ₀) := rfl
  have e : ReaderTateB.clQ f K ℓ hℓ = TateClaimTransportPi.clQ (R := ℤ_[ℓ]) (S := ℚ_[ℓ]) (ReaderTateB.cl f K ℓ hℓ) := rfl
  rw [e₀] at h₀
  rw [e]
  exact (TateClaimTransportPi.rational_iff (R := ℤ_[ℓ]) (S := ℚ_[ℓ]) (g := fun τ => ReaderTateB.gal f₀ K₀ ℓ τ)
    (g' := fun σ => ReaderTateB.gal f K ℓ σ) Φ Ψ β hcl hg).1 h₀

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "/home/claude/ext/marksT.txt" .append
  h.putStrLn "rational_transport done"

end UnivTateBTransport

#print axioms UnivTateBTransport.integral_transport
#print axioms UnivTateBTransport.rational_transport
