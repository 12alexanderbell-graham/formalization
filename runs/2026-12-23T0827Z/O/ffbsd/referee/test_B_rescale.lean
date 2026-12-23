import Mathlib

/-! Referee scratch: reader B's `NeronTateData` axioms are preserved by rescaling the pairing by 2,
so the structure does not pin the Néron–Tate pairing (copied definitions from B, verbatim). -/

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace RefTestB

structure AbelianVariety (K : Type u) [Field K] where
  X : Over (Spec (CommRingCat.of K))
  [grp : GrpObj X]
  proper : IsProper X.hom
  geomInt : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety.grp

variable {K : Type u} [Field K]

noncomputable abbrev specOver (K : Type u) [Field K] (L : Type u) [CommRing L] [Algebra K L] :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

instance (A : AbelianVariety K) : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.geomInt
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev AP (A : AbelianVariety K) (L : Type u) [CommRing L] [Algebra K L] : Type u :=
  Additive (specOver K L ⟶ A.X)

noncomputable def ptComp {A B : AbelianVariety K} (φ : A.X ⟶ B.X) (P : AP A K) : AP B K :=
  Additive.ofMul (P.toMul ≫ φ)

structure NeronTateData (A : AbelianVariety K) (q : ℕ) where
  B : AbelianVariety K
  pair : AP A K → AP B K → ℝ
  add_left : ∀ P P' Q, pair (P + P') Q = pair P Q + pair P' Q
  add_right : ∀ P Q Q', pair P (Q + Q') = pair P Q + pair P Q'
  rat : ∀ P Q, ∃ r : ℚ, pair P Q = r * Real.log q
  nondeg_left : ∀ P, (∀ Q, pair P Q = 0) → P ∈ AddCommGroup.torsion (AP A K)
  nondeg_right : ∀ Q, (∀ P, pair P Q = 0) → Q ∈ AddCommGroup.torsion (AP B K)
  dim_eq : topologicalKrullDim B.X.left = topologicalKrullDim A.X.left
  polarization : ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ IsFinite φ.left ∧ Surjective φ.left ∧
    ∀ P, 0 ≤ pair P (ptComp φ P)

/-- Twice the pairing is again a `NeronTateData`: the axioms do not fix the scale. -/
def rescale {A : AbelianVariety K} {q : ℕ} (T : NeronTateData A q) : NeronTateData A q where
  B := T.B
  pair P Q := 2 * T.pair P Q
  add_left P P' Q := by rw [T.add_left]; ring
  add_right P Q Q' := by rw [T.add_right]; ring
  rat P Q := by
    obtain ⟨r, hr⟩ := T.rat P Q
    exact ⟨2 * r, by rw [hr]; push_cast; ring⟩
  nondeg_left P h := T.nondeg_left P fun Q => by simpa using h Q
  nondeg_right Q h := T.nondeg_right Q fun P => by simpa using h P
  dim_eq := T.dim_eq
  polarization := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := T.polarization
    exact ⟨φ, h1, h2, h3, fun P => by have := h4 P; positivity⟩

end RefTestB
