import Mathlib
import Readings.Cancellation
import ComparatorChallenges.ComplexCancellation

/-! # Target O, family O33: Corollary 1.2, first half, from the frozen theorem (run 2026-12-18T1027Z)

Corollary 1.2 of the source: "H is not a coordinate of P = ℂ[p,s,u,F,J], but is a coordinate of P[w]". The release
has no Lean statement of it (scope document 047 discloses it). This module proves the FIRST half for readers A and B
from the frozen `OAI.ComplexCancellation.main` (taken with `type_of%`): if some ℂ-algebra automorphism of P sent a
variable to H, then P ⧸ (H) ≃ₐ[ℂ] ℂ[4 variables] (`quot_of_isCoordinate`, general tool below), contradicting the
frozen `A ≄ ℂ[4]`. Reader C states the corollary over an arbitrary field k, which the frozen theorem (over ℂ) does
not reach; C's half is proved here at k = ℂ only (`C_not_coord_complex`). The second half ("a coordinate of P[w]")
is not derived: OpenAI's library proves A[w] ≃ₐ ℂ[5] by an explicit isomorphism (`Cylinder.equivalence`, built
from `forward`/`backward` and `Cylinder.model`), not by an automorphism of P[w] sending H to a variable, and an
isomorphism A[w] ≅ ℂ[5] does not by itself make H a coordinate (that is the embedding problem). -/

namespace TargetO.CancellationCor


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


/-- Reader A: H is not a coordinate of P (first half of Corollary 1.2). -/
theorem A_not_coord : (type_of% @OAI.ComplexCancellation.main) → ¬ ReaderA.IsCoordinate ReaderA.H := by
  rintro ⟨-, -, -, -, h4⟩ hc
  have hA : ReaderA.H = OAI.ComplexCancellation.H := rfl
  rw [hA] at hc
  exact h4 (quot_of_isCoordinate (n := 4) _ hc)

/-- Reader B: H is not a coordinate of P (first half of Corollary 1.2). -/
theorem B_not_coord : (type_of% @OAI.ComplexCancellation.main) → ¬ ReaderB.IsCoordinate ReaderB.H := by
  rintro ⟨-, -, -, -, h4⟩ hc
  have hB : ReaderB.H = OAI.ComplexCancellation.H := rfl
  rw [hB] at hc
  exact h4 (quot_of_isCoordinate (n := 4) _ hc)

/-- Reader C at k = ℂ only (C states the corollary over every field). -/
theorem C_not_coord_complex : (type_of% @OAI.ComplexCancellation.main) →
    ¬ ReaderC.IsCoordinate (ReaderC.Hpoly (k := ℂ)) := by
  rintro ⟨-, -, -, -, h4⟩ ⟨i, e, he⟩
  have hC : ReaderC.Hpoly (k := ℂ) = OAI.ComplexCancellation.H := rfl
  rw [hC] at he
  exact h4 (quot_of_isCoordinate (n := 4) _ ⟨e, i, he⟩)

end TargetO.CancellationCor

#print axioms TargetO.CancellationCor.quot_of_isCoordinate
#print axioms TargetO.CancellationCor.A_not_coord
#print axioms TargetO.CancellationCor.B_not_coord
#print axioms TargetO.CancellationCor.C_not_coord_complex
