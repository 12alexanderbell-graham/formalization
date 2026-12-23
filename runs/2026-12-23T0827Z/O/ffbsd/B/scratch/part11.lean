
section Height
variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- `φ(P)` for a morphism `φ : A ⟶ B` and `P ∈ A(K)`. -/
noncomputable def ptComp {A B : AbelianVariety K} (φ : A.X ⟶ B.X) (P : AP A K) : AP B K :=
  Additive.ofMul (P.toMul ≫ φ)

/-- The dual abelian variety `B = A^∨` together with the Néron–Tate pairing
`⟨ , ⟩ : A(K) × A^∨(K) → ℝ`, as data with axioms (see the comment block). -/
structure NeronTateData (q : ℕ) where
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

variable {A}

/-- `Reg(A) = |det ⟨P_i, Q_j⟩|` for `ℤ`-bases of `A(K)/tors` and `A^∨(K)/tors`
(lifted arbitrarily; the pairing kills torsion). -/
noncomputable def regulator {q : ℕ} (T : NeronTateData A q) {r : ℕ}
    (b₁ : Module.Basis (Fin r) ℤ (AP A K ⧸ AddCommGroup.torsion (AP A K)))
    (b₂ : Module.Basis (Fin r) ℤ (AP T.B K ⧸ AddCommGroup.torsion (AP T.B K))) : ℝ :=
  |Matrix.det (Matrix.of fun i j => T.pair (Quotient.out (b₁ i)) (Quotient.out (b₂ j)))|

end Height
