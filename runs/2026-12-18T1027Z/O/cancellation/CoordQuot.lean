import Mathlib

/-! # Quotient of a polynomial ring by a coordinate (run 2026-12-18T1027Z, target O, family O33)

General tool: if an `R`-algebra automorphism of `R[X_0, …, X_n]` sends a variable to `f`, then
`R[X_0, …, X_n] ⧸ (f) ≃ₐ[R] R[X_0, …, X_{n-1}]`. So a polynomial whose quotient is not a polynomial ring in one
variable fewer is not a coordinate. Used for O33 Corollary 1.2, first half ("H is not a coordinate of P"), from the
frozen `A ≄ ℂ[4]`. -/

namespace TargetO.CoordQuot

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- general tool: `R[X_0, …, X_n] ⧸ (X_0) ≃ₐ[R] R[X_0, …, X_{n-1}]`. -/
noncomputable def quotX0 (n : ℕ) :
    (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {(X 0 : MvPolynomial (Fin (n + 1)) R)}) ≃ₐ[R]
      MvPolynomial (Fin n) R :=
  (Ideal.quotientEquivAlg _ (Ideal.span {(Polynomial.X - Polynomial.C 0 :
      Polynomial (MvPolynomial (Fin n) R))}) (finSuccEquiv R n) (by
        rw [Ideal.map_span, Set.image_singleton]
        simp [finSuccEquiv_X_zero])).trans
    ((Polynomial.quotientSpanXSubCAlgEquiv (0 : MvPolynomial (Fin n) R)).restrictScalars R)

/-- general tool: the quotient by the image of a variable under an automorphism. -/
noncomputable def quotOfCoord {σ : Type*} (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) (i : σ) :
    (MvPolynomial σ R ⧸ Ideal.span {e (X i)}) ≃ₐ[R] (MvPolynomial σ R ⧸ Ideal.span {(X i : MvPolynomial σ R)}) :=
  Ideal.quotientEquivAlg _ _ e.symm (by
    rw [Ideal.map_span, Set.image_singleton]
    simp)

/-- general tool: a coordinate of `R[X_0, …, X_n]` (an automorphism sends some variable to `f`) has quotient
`R[X_0, …, X_{n-1}]`. -/
theorem quot_of_isCoordinate {n : ℕ} (f : MvPolynomial (Fin (n + 1)) R)
    (h : ∃ (e : MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)), e (X i) = f) :
    Nonempty ((MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {f}) ≃ₐ[R] MvPolynomial (Fin n) R) := by
  obtain ⟨e, i, rfl⟩ := h
  -- move the variable to index 0 by the transposition (0 i)
  let s : MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
    renameEquiv R (Equiv.swap 0 i)
  have hs : s (X 0) = X i := by simp [s, renameEquiv, rename_X]
  have he : (s.trans e) (X 0) = e (X i) := by simp [AlgEquiv.trans_apply, hs]
  rw [← he]
  exact ⟨(quotOfCoord (s.trans e) 0).trans (quotX0 n)⟩

end TargetO.CoordQuot

#print axioms TargetO.CoordQuot.quot_of_isCoordinate
