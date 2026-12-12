import Closure.Hypercone

/-!
# O123 (`hyperbolic`): `DetXDivides`, and reader B's `reading_cor12_exists_homogeneous`

Extends `Closure.Hypercone` (runs/2026-12-03T0028Z/O/hyperbolic/closure/Closure.lean, not edited).

* `detX_divides : DetXDivides` (`det X ∣ p` in `MvPolynomial ReaderA.Idx ℝ`). Proof: modulo the ideal
  `(det X)` the matrix `(det X) • Z - Φ_y(adj X)` is `-Φ_y(adj X)`, so `p ≡ det Φ_y(adj X)` (`(-1)^4 = 1`).
  Over any commutative ring and for any `4 × 4` matrix `X` (symmetry not needed):
  - `det_block`: `det [[t, -(sQ)ᵀ], [-Qu, a Q]] = a² det Q (a t - sᵀ Q u)` (free entries, `ring`);
  - `phi_eq_block`: the frozen `phi y S` has this shape with `a = S₀₀`, `t = tr(Q T)`, `sₖ = S₀,ₖ₊₁`,
    `uₖ = Sₖ₊₁,₀`, `Q = qMatrix y`; so `a t - sᵀQu = Σᵢₖ Qᵢₖ (S₀₀ Sₖ₊₁,ᵢ₊₁ - S₀,ᵢ₊₁ Sₖ₊₁,₀)`;
  - `adj_jacobi`: for `S = adj X`, the nine `2 × 2` minors `S₀₀ Sₖ₊₁,ᵢ₊₁ - S₀,ᵢ₊₁ Sₖ₊₁,₀` equal `det X`
    times a `2 × 2` minor of `X` (Jacobi, `n = 4`; cofactors expanded, `ring`; minors computed with sympy);
  - `det_phi_adj`: hence `det (phi y (adj X)) = det X * c` with `c` explicit (`linear_combination`).
  Reader A's `Φ_y` is the frozen `phi` on the symmetric `adj Xvar` (`phiA_eq`).
* `closure_B_cor12_exists_homogeneous`: `q` with `p = det X · q` is a `RepQ` (`repQ_iff`) and homogeneous of
  degree 16 (`isHomogeneous_of_mul_left`). The homogeneity of `p` (degree 20) is proved here directly
  (`pPoly_isHomogeneous`: every entry of `(det X) • Z - Φ_y(adj X)` is homogeneous of degree 5), NOT taken
  from the frozen `main_result` (conjunct 2): `closure_B_cor12_exists_homogeneous_of detX_divides` also
  typechecks, but then inherits the placeholder proof of the frozen (unproved) challenge statement.
  So this reading is closed unconditionally, independently of the frozen theorem.
No other reading of `Closure.lean` was conditional on `DetXDivides` alone (`reading_cor_1_2`, reader B's
`same_cone`/`not_spectrahedral` and the abstracts also need `SameCone`).
-/

namespace HyperbolicClosure
open OAI.Paper256 Matrix

section DetXGeneric
variable {R : Type*} [CommRing R]

theorem sa0 : Fin.succAbove (0 : Fin 4) = ![1, 2, 3] := by ext k; fin_cases k <;> rfl
theorem sa1 : Fin.succAbove (1 : Fin 4) = ![0, 2, 3] := by ext k; fin_cases k <;> rfl
theorem sa2 : Fin.succAbove (2 : Fin 4) = ![0, 1, 3] := by ext k; fin_cases k <;> rfl
theorem sa3 : Fin.succAbove (3 : Fin 4) = ![0, 1, 2] := by ext k; fin_cases k <;> rfl

theorem det4 (A : Matrix (Fin 4) (Fin 4) R) : A.det =
    A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
      + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
    - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
      + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
    + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
      + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
    - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
      + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply, sa0, sa1, sa2, sa3]
  simp
  ring


theorem adj_jacobi (X : Matrix (Fin 4) (Fin 4) R) :
    let S := adjugate X
    S 0 0 * S 1 1 - S 0 1 * S 1 0 = X.det * (X 2 2 * X 3 3 - X 2 3 * X 3 2) ∧
    S 0 0 * S 2 1 - S 0 1 * S 2 0 = X.det * (-(X 2 1 * X 3 3) + X 2 3 * X 3 1) ∧
    S 0 0 * S 3 1 - S 0 1 * S 3 0 = X.det * (X 2 1 * X 3 2 - X 2 2 * X 3 1) ∧
    S 0 0 * S 1 2 - S 0 2 * S 1 0 = X.det * (-(X 1 2 * X 3 3) + X 1 3 * X 3 2) ∧
    S 0 0 * S 2 2 - S 0 2 * S 2 0 = X.det * (X 1 1 * X 3 3 - X 1 3 * X 3 1) ∧
    S 0 0 * S 3 2 - S 0 2 * S 3 0 = X.det * (-(X 1 1 * X 3 2) + X 1 2 * X 3 1) ∧
    S 0 0 * S 1 3 - S 0 3 * S 1 0 = X.det * (X 1 2 * X 2 3 - X 1 3 * X 2 2) ∧
    S 0 0 * S 2 3 - S 0 3 * S 2 0 = X.det * (-(X 1 1 * X 2 3) + X 1 3 * X 2 1) ∧
    S 0 0 * S 3 3 - S 0 3 * S 3 0 = X.det * (X 1 1 * X 2 2 - X 1 2 * X 2 1) := by
  intro S
  simp only [S, adjugate_fin_succ_eq_det_submatrix, det_fin_three, submatrix_apply, sa0, sa1, sa2,
    sa3, det4]
  simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem det_block (t a s0 s1 s2 u0 u1 u2 : R) (Q : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (!![t, -(s0 * Q 0 0 + s1 * Q 1 0 + s2 * Q 2 0),
        -(s0 * Q 0 1 + s1 * Q 1 1 + s2 * Q 2 1), -(s0 * Q 0 2 + s1 * Q 1 2 + s2 * Q 2 2);
      -(Q 0 0 * u0 + Q 0 1 * u1 + Q 0 2 * u2), a * Q 0 0, a * Q 0 1, a * Q 0 2;
      -(Q 1 0 * u0 + Q 1 1 * u1 + Q 1 2 * u2), a * Q 1 0, a * Q 1 1, a * Q 1 2;
      -(Q 2 0 * u0 + Q 2 1 * u1 + Q 2 2 * u2), a * Q 2 0, a * Q 2 1, a * Q 2 2] :
        Matrix (Fin 4) (Fin 4) R) =
      a ^ 2 * Q.det * (a * t - (s0 * (Q 0 0 * u0 + Q 0 1 * u1 + Q 0 2 * u2)
        + s1 * (Q 1 0 * u0 + Q 1 1 * u1 + Q 1 2 * u2)
        + s2 * (Q 2 0 * u0 + Q 2 1 * u1 + Q 2 2 * u2))) := by
  rw [det4, det_fin_three]
  simp
  ring

theorem phi_eq_block (y : Fin 3 → R) (S : Mat 4 R) :
    phi y S = (let Q := qMatrix y
      !![Matrix.trace (Q * S.submatrix Fin.succ Fin.succ),
        -(S 0 1 * Q 0 0 + S 0 2 * Q 1 0 + S 0 3 * Q 2 0),
        -(S 0 1 * Q 0 1 + S 0 2 * Q 1 1 + S 0 3 * Q 2 1),
        -(S 0 1 * Q 0 2 + S 0 2 * Q 1 2 + S 0 3 * Q 2 2);
      -(Q 0 0 * S 1 0 + Q 0 1 * S 2 0 + Q 0 2 * S 3 0), S 0 0 * Q 0 0, S 0 0 * Q 0 1, S 0 0 * Q 0 2;
      -(Q 1 0 * S 1 0 + Q 1 1 * S 2 0 + Q 1 2 * S 3 0), S 0 0 * Q 1 0, S 0 0 * Q 1 1, S 0 0 * Q 1 2;
      -(Q 2 0 * S 1 0 + Q 2 1 * S 2 0 + Q 2 2 * S 3 0), S 0 0 * Q 2 0, S 0 0 * Q 2 1,
        S 0 0 * Q 2 2]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phi, Fin.sum_univ_three] <;> rfl

theorem det_phi_adj (y : Fin 3 → R) (X : Mat 4 R) :
    (phi y (adjugate X)).det = X.det * (adjugate X 0 0 ^ 2 * (qMatrix y).det *
      (qMatrix y 0 0 * (X 2 2 * X 3 3 - X 2 3 * X 3 2)
        + qMatrix y 0 1 * (-(X 2 1 * X 3 3) + X 2 3 * X 3 1)
        + qMatrix y 0 2 * (X 2 1 * X 3 2 - X 2 2 * X 3 1)
        + qMatrix y 1 0 * (-(X 1 2 * X 3 3) + X 1 3 * X 3 2)
        + qMatrix y 1 1 * (X 1 1 * X 3 3 - X 1 3 * X 3 1)
        + qMatrix y 1 2 * (-(X 1 1 * X 3 2) + X 1 2 * X 3 1)
        + qMatrix y 2 0 * (X 1 2 * X 2 3 - X 1 3 * X 2 2)
        + qMatrix y 2 1 * (-(X 1 1 * X 2 3) + X 1 3 * X 2 1)
        + qMatrix y 2 2 * (X 1 1 * X 2 2 - X 1 2 * X 2 1))) := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := adj_jacobi X
  rw [phi_eq_block]
  simp only []
  rw [det_block]
  simp only [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, diag_apply, submatrix_apply]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
  linear_combination (adjugate X 0 0 ^ 2 * (qMatrix y).det) * (qMatrix y 0 0 * h00 + qMatrix y 0 1 * h01 + qMatrix y 0 2 * h02 + qMatrix y 1 0 * h10 + qMatrix y 1 1 * h11 + qMatrix y 1 2 * h12 + qMatrix y 2 0 * h20 + qMatrix y 2 1 * h21 + qMatrix y 2 2 * h22)

end DetXGeneric

theorem detX_divides : DetXDivides := by
  have hX : (ReaderA.Xvar)ᵀ = ReaderA.Xvar :=
    symmetricCoordinates_transpose (R := MvPolynomial ReaderA.Idx ℝ)
      (fun ij => MvPolynomial.X (Sum.inl ij))
  have hP : ReaderA.Phi ReaderA.yvar (adjugate ReaderA.Xvar) =
      phi ReaderA.yvar (adjugate ReaderA.Xvar) :=
    phiA_eq _ _ (by rw [adjugate_transpose, hX])
  set I : Ideal (MvPolynomial ReaderA.Idx ℝ) := Ideal.span {ReaderA.detX} with hI
  have hd : Ideal.Quotient.mk I (Matrix.det ReaderA.Xvar) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hmem : ReaderA.pPoly ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    unfold ReaderA.pPoly
    rw [RingHom.map_det, hP]
    have hM : (Ideal.Quotient.mk I).mapMatrix
        (Matrix.det ReaderA.Xvar • ReaderA.Zvar - phi ReaderA.yvar (adjugate ReaderA.Xvar)) =
        -((Ideal.Quotient.mk I).mapMatrix (phi ReaderA.yvar (adjugate ReaderA.Xvar))) := by
      ext i j
      simp [hd]
    rw [hM, det_neg, ← RingHom.map_det, det_phi_adj, map_mul, hd]
    simp
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hmem
  exact ⟨q, hq⟩

/-! ### Homogeneity of `p` of degree 20, without the frozen theorem -/

theorem det_isHomogeneous' {σ : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ))
    (k : ℕ) (h : ∀ i j, (M i j).IsHomogeneous k) : M.det.IsHomogeneous (n * k) := by
  rw [Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ => ?_
  have h1 : (((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℝ)).IsHomogeneous 0 := by
    rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ)]
    exact MvPolynomial.isHomogeneous_C _ _
  have h2 : (∏ i, M (s i) i).IsHomogeneous (∑ _i : Fin n, k) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => h _ _)
  simpa using h1.mul h2

theorem Xvar_isHomogeneous (i j : Fin 4) : (ReaderA.Xvar i j).IsHomogeneous 1 := by
  simp only [ReaderA.Xvar, ReaderA.symOf, Matrix.of_apply]
  split_ifs <;> exact MvPolynomial.isHomogeneous_X _ _

theorem Zvar_isHomogeneous (i j : Fin 4) : (ReaderA.Zvar i j).IsHomogeneous 1 := by
  simp only [ReaderA.Zvar, ReaderA.symOf, Matrix.of_apply]
  split_ifs <;> exact MvPolynomial.isHomogeneous_X _ _

theorem adjXvar_isHomogeneous (i j : Fin 4) : (adjugate ReaderA.Xvar i j).IsHomogeneous 3 := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  have h1 : ((-1 : MvPolynomial ReaderA.Idx ℝ) ^ (j + i : ℕ)).IsHomogeneous 0 := by
    rw [show (-1 : MvPolynomial ReaderA.Idx ℝ) = MvPolynomial.C (-1) by simp]
    simpa using (MvPolynomial.isHomogeneous_C ReaderA.Idx (-1 : ℝ)).pow (j + i : ℕ)
  have h2 := det_isHomogeneous' (ReaderA.Xvar.submatrix j.succAbove i.succAbove) 1
    (fun a b => Xvar_isHomogeneous _ _)
  simpa using h1.mul h2

theorem qMatrix_isHomogeneous (i j : Fin 3) : (qMatrix ReaderA.yvar i j).IsHomogeneous 2 := by
  unfold qMatrix ReaderA.yvar
  split_ifs
  · exact ((MvPolynomial.isHomogeneous_X _ _).pow 2).add ((MvPolynomial.isHomogeneous_X _ _).pow 2)
  · exact ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).neg

theorem phi_isHomogeneous (i j : Fin 4) :
    (phi ReaderA.yvar (adjugate ReaderA.Xvar) i j).IsHomogeneous 5 := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [phi, Fin.cases_zero, Fin.cases_succ, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.submatrix_apply]
  · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => MvPolynomial.IsHomogeneous.sum _ _ _
      fun b _ => (qMatrix_isHomogeneous _ _).mul (adjXvar_isHomogeneous _ _)
  · exact (MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ =>
      (adjXvar_isHomogeneous _ _).mul (qMatrix_isHomogeneous _ _)).neg
  · exact (MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ =>
      (qMatrix_isHomogeneous _ _).mul (adjXvar_isHomogeneous _ _)).neg
  · exact (adjXvar_isHomogeneous _ _).mul (qMatrix_isHomogeneous _ _)

theorem pPoly_isHomogeneous : ReaderA.pPoly.IsHomogeneous 20 := by
  have hX : (ReaderA.Xvar)ᵀ = ReaderA.Xvar :=
    symmetricCoordinates_transpose (R := MvPolynomial ReaderA.Idx ℝ)
      (fun ij => MvPolynomial.X (Sum.inl ij))
  have hP : ReaderA.Phi ReaderA.yvar (adjugate ReaderA.Xvar) =
      phi ReaderA.yvar (adjugate ReaderA.Xvar) :=
    phiA_eq _ _ (by rw [adjugate_transpose, hX])
  unfold ReaderA.pPoly
  rw [hP]
  refine det_isHomogeneous' _ 5 fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((detX_homogeneous : (Matrix.det ReaderA.Xvar).IsHomogeneous 4).mul
    (Zvar_isHomogeneous i j)).sub (phi_isHomogeneous i j)

/-- Corollary 1.2 (reader B, existence of the homogeneous quotient), closed unconditionally:
homogeneity of `q` from `pPoly_isHomogeneous`, not from conjunct 2 of the frozen `main_result`. -/
theorem closure_B_cor12_exists_homogeneous :
    type_of% @ReaderB.reading_cor12_exists_homogeneous := by
  obtain ⟨q, hq⟩ := detX_divides
  exact ⟨q, (repQ_iff q).2 hq, isHomogeneous_of_mul_left detX_homogeneous detX_ne_zero
    (by rw [← hq]; exact pPoly_isHomogeneous)⟩

end HyperbolicClosure

#print axioms HyperbolicClosure.detX_divides
#print axioms HyperbolicClosure.closure_B_cor12_exists_homogeneous
#print axioms HyperbolicClosure.pPoly_isHomogeneous
