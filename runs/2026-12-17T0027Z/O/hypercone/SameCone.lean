import Closure.Hypercone
import Closure.HyperconeDetX

/-!
# O123: `SameCone` (Corollary 1.2, `Λ₊(q, e) = Λ₊(p, e)`) proved, with no convexity theory

Run 2026-12-17T0027Z. `HyperbolicClosure.SameCone` (stated by run 2026-12-03T0028Z as the one
missing fact behind Corollary 1.2 and the abstract) is proved here: `sameCone`.

The paper (`reduced-polynomial.tex`) argues through Gårding's convexity of hyperbolicity cones,
which is not in Mathlib. This closure uses a different, purely algebraic route:

* `Q(y)` is positive semidefinite (`qMatrix_psd`: principal minors; the proof of the three
  auxiliary inequalities is copied from OpenAI's `OAI/Analysis/HyperbolicCones/FormPositive.lean`,
  which cannot be imported next to the frozen challenge, since both declare `OAI.Paper256.*`).
* So `Q(y) = Rᵀ R` for a real `3 × 3` matrix `R` (spectral theorem), and then
  `Φ_y(M) = ∑ᵢ Gᵢ M Gᵢᵀ` with `Gᵢ = ∑ⱼ Rᵢⱼ Kⱼ` (`phi_eq_sum`), where `Kⱼ` are the paper's
  matrices `[[0, eⱼᵀ], [-eⱼ, 0]]`.
* For a point `x = (X, Z, y)` define the real symmetric `16 × 16` matrix
  `H(x) = [[I₃ ⊗ X, -B], [-Bᵀ, Z]]` with `B` the stacked `Gᵢᵀ` (`Hm`). By the Schur complement,
  `det(t I - H(x)) = det(t I - X)³ · det((t I - Z) - Φ_y((t I - X)⁻¹))`, which is `q(t e - x)`
  wherever `det(t I - X) ≠ 0`; two polynomials in `t` that agree off a finite set are equal, so
  `t ↦ q(t e - x)` IS the characteristic polynomial of the symmetric matrix `H(x)`
  (`restrictLine_q_eq_charpoly`).
* If `X` is not positive semidefinite, `H(x)` is not either (test vector `(u, 0, 0, 0)`), so `H(x)`
  has a negative eigenvalue, which is a negative root of `t ↦ q(t e - x)`: `x ∉ Λ₊(q, e)`
  (`psd_of_mem_hypCone`). With `p = det X · q` this gives `Λ₊(q, e) = Λ₊(p, e)` (`sameCone`).

Only the frozen challenge's definitions and run 2026-12-03T0028Z's bridges are used; the frozen
theorem `main_result` enters only through the earlier closure's lemmas.
-/

namespace HyperbolicSameCone

open OAI.Paper256 HyperbolicClosure Matrix
open scoped Matrix

/-! ### 1. `Q(y)` is positive semidefinite -/

/-- Copied from OpenAI's `FormPositive.lean` (`cyclic_cubic_nonnegative`). -/
theorem cyclic_cubic_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a ^ 2 * b + b ^ 2 * c + c ^ 2 * a - 3 * a * b * c := by
  have aux (a b c : ℝ) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) :
      0 ≤ a ^ 2 * b + b ^ 2 * c + c ^ 2 * a - 3 * a * b * c := by
    have h := add_nonneg
      (mul_nonneg hc (add_nonneg (sq_nonneg (a - b))
        (mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hcb))))
      (mul_nonneg (sq_nonneg (a - c)) (sub_nonneg.mpr hcb))
    nlinarith only [h]
  rcases le_total a b with hab | hba
  · rcases le_total a c with hac | hca
    · nlinarith only [aux b c a ha hab hac]
    · exact aux a b c hc hca (hca.trans hab)
  · rcases le_total b c with hbc | hcb
    · nlinarith only [aux c a b hb hbc hba]
    · exact aux a b c hc (hcb.trans hba) hcb

/-- Copied from OpenAI's `FormPositive.lean`. -/
theorem quadratic_two_nonneg (a b c x y : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : b ^ 2 ≤ a * c) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    simpa [ha0, hb0] using mul_nonneg hc (sq_nonneg y)
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := add_nonneg (sq_nonneg (a * x + b * y))
      (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y))
    have hm : 0 ≤ a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
      nlinarith only [h]
    exact nonneg_of_mul_nonneg_right hm hapos

/-- Copied from OpenAI's `FormPositive.lean`. -/
theorem quadratic_three_nonneg (a b c d e f x y z : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hab : b ^ 2 ≤ a * d) (hac : c ^ 2 ≤ a * f) (hdf : e ^ 2 ≤ d * f)
    (hdet : 0 ≤ a * d * f - a * e ^ 2 - b ^ 2 * f + 2 * b * c * e - c ^ 2 * d) :
    0 ≤ a * x ^ 2 + d * y ^ 2 + f * z ^ 2 +
      2 * b * x * y + 2 * c * x * z + 2 * e * y * z := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    have h := quadratic_two_nonneg d e f y z hd hf hdf
    simpa [ha0, hb0, hc0, add_comm, add_left_comm, add_assoc] using h
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hsmall : (a * e - b * c) ^ 2 ≤ (a * d - b ^ 2) * (a * f - c ^ 2) := by
      nlinarith only [mul_nonneg ha hdet]
    have hs := quadratic_two_nonneg (a * d - b ^ 2) (a * e - b * c)
      (a * f - c ^ 2) y z (sub_nonneg.mpr hab) (sub_nonneg.mpr hac) hsmall
    have hm : 0 ≤ a * (a * x ^ 2 + d * y ^ 2 + f * z ^ 2 +
        2 * b * x * y + 2 * c * x * z + 2 * e * y * z) := by
      nlinarith only [sq_nonneg (a * x + b * y + c * z), hs]
    exact nonneg_of_mul_nonneg_right hm hapos

theorem qMatrix_apply' (y : Fin 3 → ℝ) (i j : Fin 3) :
    qMatrix y i j = if i = j then y i ^ 2 + y (i + 1) ^ 2 else -(y i * y j) := rfl

/-- `Q(y) ⪰ 0` (`zᵀ Q(y) z` is the Choi–Lam form), by its principal minors. -/
theorem qMatrix_psd (y : Fin 3 → ℝ) : (qMatrix y).PosSemidef := by
  have hH : (qMatrix y).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qMatrix_apply'] <;> ring
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  have h := quadratic_three_nonneg (y 0 ^ 2 + y 1 ^ 2) (-(y 0 * y 1)) (-(y 0 * y 2))
    (y 1 ^ 2 + y 2 ^ 2) (-(y 1 * y 2)) (y 2 ^ 2 + y 0 ^ 2) (x 0) (x 1) (x 2)
    (by positivity) (by positivity) (by positivity)
    (by nlinarith [sq_nonneg (y 0 * y 2), sq_nonneg (y 1 ^ 2), sq_nonneg (y 1 * y 2)])
    (by nlinarith [sq_nonneg (y 0 ^ 2), sq_nonneg (y 1 * y 2), sq_nonneg (y 1 * y 0)])
    (by nlinarith [sq_nonneg (y 1 * y 0), sq_nonneg (y 2 ^ 2), sq_nonneg (y 2 * y 0)])
    (by
      have := cyclic_cubic_nonneg (y 0 ^ 2) (y 2 ^ 2) (y 1 ^ 2) (sq_nonneg _) (sq_nonneg _)
        (sq_nonneg _)
      nlinarith only [this])
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, qMatrix_apply']
  simp
  nlinarith only [h]

/-! ### 2. `Φ_y` as a sum of congruences -/

/-- The frozen `phi` with the matrix `Q` in place of `qMatrix y`. -/
def phiQ (Q : Mat 3 ℝ) (X : Mat 4 ℝ) : Mat 4 ℝ :=
  fun i j => Fin.cases
    (Fin.cases
      (Matrix.trace (Q * X.submatrix Fin.succ Fin.succ))
      (fun j => -(∑ k, X 0 k.succ * Q k j)) j)
    (fun i => Fin.cases
      (-(∑ k, Q i k * X k.succ 0))
      (fun j => X 0 0 * Q i j) j) i

theorem phi_eq_phiQ (y : Fin 3 → ℝ) (X : Mat 4 ℝ) : phi y X = phiQ (qMatrix y) X := rfl

theorem phiQ_add (Q₁ Q₂ : Mat 3 ℝ) (X : Mat 4 ℝ) :
    phiQ (Q₁ + Q₂) X = phiQ Q₁ X + phiQ Q₂ X := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [phiQ, Matrix.trace_add, Finset.sum_add_distrib, mul_add, add_mul] <;>
    ring

theorem phiQ_zero (X : Mat 4 ℝ) : phiQ 0 X = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [phiQ]

/-- `phiQ` as an additive map in `Q`. -/
def phiQHom (X : Mat 4 ℝ) : Mat 3 ℝ →+ Mat 4 ℝ where
  toFun Q := phiQ Q X
  map_zero' := phiQ_zero X
  map_add' Q₁ Q₂ := phiQ_add Q₁ Q₂ X

/-- `G(w) = ∑ⱼ wⱼ Kⱼ`, `Kⱼ = [[0, eⱼᵀ], [-eⱼ, 0]]`. -/
def Gm (w : Fin 3 → ℝ) : Mat 4 ℝ :=
  fun a b => Fin.cases (Fin.cases 0 (fun j => w j) b) (fun a' => Fin.cases (-w a') (fun _ => 0) b) a

set_option maxHeartbeats 2000000 in
theorem phiQ_vecMulVec (w : Fin 3 → ℝ) (M : Mat 4 ℝ) (hM : Mᵀ = M) :
    phiQ (vecMulVec w w) M = Gm w * M * (Gm w)ᵀ := by
  have hs : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  have h10 := hs 0 1; have h20 := hs 0 2; have h30 := hs 0 3
  have h21 := hs 1 2; have h31 := hs 1 3; have h32 := hs 2 3
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [phiQ, Gm, vecMulVec, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.trace,
      fc0, fc1, fc2, fc3, h10, h20, h30, h21, h31, h32] <;> ring

/-- `Φ_y(M) = ∑ᵢ Gᵢ M Gᵢᵀ` when `Q(y) = Rᵀ R` (rows `Rᵢ`), for symmetric `M`. -/
theorem phi_eq_sum (y : Fin 3 → ℝ) (R : Mat 3 ℝ) (hR : qMatrix y = Rᵀ * R) (M : Mat 4 ℝ)
    (hM : Mᵀ = M) : phi y M = ∑ i, Gm (R i) * M * (Gm (R i))ᵀ := by
  have hQ : qMatrix y = ∑ i, vecMulVec (R i) (R i) := by
    rw [hR]; ext j k
    simp [Matrix.mul_apply, vecMulVec, Matrix.sum_apply]
  rw [phi_eq_phiQ, hQ]
  have := map_sum (phiQHom M) (fun i => vecMulVec (R i) (R i)) Finset.univ
  simp only [phiQHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => phiQ_vecMulVec _ _ hM

/-- `Q(y) = Rᵀ R` for some real `3 × 3` matrix `R` (spectral theorem, eigenvalues `≥ 0`). -/
theorem exists_qMatrix_eq (y : Fin 3 → ℝ) : ∃ R : Mat 3 ℝ, qMatrix y = Rᵀ * R := by
  have hP := qMatrix_psd y
  have hA := hP.isHermitian
  set U : Mat 3 ℝ := (hA.eigenvectorUnitary : Mat 3 ℝ)
  refine ⟨diagonal (fun i => Real.sqrt (hA.eigenvalues i)) * star U, ?_⟩
  have hsp := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hstar : (star U)ᵀ = U := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [Matrix.transpose_mul, hstar, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
    (diagonal _), diagonal_mul_diagonal]
  have hd : (fun i => Real.sqrt (hA.eigenvalues i) * Real.sqrt (hA.eigenvalues i)) =
      (RCLike.ofReal ∘ hA.eigenvalues : Fin 3 → ℝ) := by
    funext i
    simp [Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
  rw [hd, ← Matrix.mul_assoc]
  exact hsp

/-! ### 3. The symmetric matrix `H(x)` and its characteristic polynomial -/

/-- The index type of `H`: three copies of `Fin 4` (block index last, as in `blockDiagonal`),
then `Fin 4`. -/
abbrev HIdx : Type := (Fin 4 × Fin 3) ⊕ Fin 4

/-- `B` stacks the matrices `Gᵢᵀ`: `B (a, i) b = Gᵢ b a`. -/
def Bm (R : Mat 3 ℝ) : Matrix (Fin 4 × Fin 3) (Fin 4) ℝ := fun ai b => Gm (R ai.2) b ai.1

/-- `H = [[I₃ ⊗ X, -B], [-Bᵀ, Z]]`. -/
def Hm (R : Mat 3 ℝ) (X Z : Mat 4 ℝ) : Matrix HIdx HIdx ℝ :=
  fromBlocks (blockDiagonal fun _ => X) (-Bm R) (-(Bm R)ᵀ) Z

theorem BtDB (R : Mat 3 ℝ) (N : Mat 4 ℝ) :
    (Bm R)ᵀ * blockDiagonal (fun _ : Fin 3 => N) * Bm R = ∑ i, Gm (R i) * N * (Gm (R i))ᵀ := by
  ext b c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Bm, blockDiagonal_apply', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact Finset.sum_comm

theorem Hm_isHermitian (R : Mat 3 ℝ) (X Z : Mat 4 ℝ) (hX : Xᵀ = X) (hZ : Zᵀ = Z) :
    (Hm R X Z).IsHermitian := by
  refine IsHermitian.fromBlocks ?_ ?_ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [transpose_apply, blockDiagonal_apply']
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl]; exact congrFun (congrFun hX a) b
    · rw [if_neg h, if_neg (Ne.symm h)]
  · rw [conjTranspose_eq_transpose_of_trivial, transpose_neg]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hZ]

theorem sub_Hm (R : Mat 3 ℝ) (X Z : Mat 4 ℝ) (t : ℝ) :
    scalar HIdx t - Hm R X Z =
      fromBlocks (blockDiagonal fun _ => scalar (Fin 4) t - X) (Bm R) (Bm R)ᵀ
        (scalar (Fin 4) t - Z) := by
  ext (⟨a, i⟩ | a) (⟨b, j⟩ | b)
  · simp only [Hm, scalar_apply, Matrix.sub_apply, diagonal_apply, fromBlocks_apply₁₁,
      blockDiagonal_apply']
    by_cases h : i = j
    · subst h; by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · simp [h, blockDiagonal_apply']
  · simp [Hm, scalar_apply, diagonal_apply]
  · simp [Hm, scalar_apply, diagonal_apply]
  · simp [Hm, scalar_apply, diagonal_apply]

/-- Schur complement: `det(t I - H) = det(t I - X)³ · det((t I - Z) - Σ Gᵢ (t I - X)⁻¹ Gᵢᵀ)`. -/
theorem det_sub_Hm (R : Mat 3 ℝ) (X Z : Mat 4 ℝ) (t : ℝ) (hW : (scalar (Fin 4) t - X).det ≠ 0) :
    (scalar HIdx t - Hm R X Z).det = (scalar (Fin 4) t - X).det ^ 3 *
      ((scalar (Fin 4) t - Z) - ∑ i, Gm (R i) * (scalar (Fin 4) t - X)⁻¹ * (Gm (R i))ᵀ).det := by
  rw [sub_Hm]
  set W := scalar (Fin 4) t - X with hWdef
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.mpr hW
  have hBu : IsUnit (blockDiagonal fun _ : Fin 3 => W).det := by
    rw [det_blockDiagonal]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hWu.pow 3
  letI : Invertible (blockDiagonal fun _ : Fin 3 => W) := invertibleOfIsUnitDet _ hBu
  rw [det_fromBlocks₁₁, det_blockDiagonal]
  have hinv : ⅟(blockDiagonal fun _ : Fin 3 => W) = blockDiagonal fun _ => W⁻¹ := by
    rw [invOf_eq_nonsing_inv]
    apply inv_eq_right_inv
    rw [← blockDiagonal_mul, mul_nonsing_inv _ hWu]
    exact blockDiagonal_one
  rw [hinv, BtDB]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 4. `t ↦ q(t e - x)` is the characteristic polynomial of `H(x)` -/

theorem eval_restrictLine {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℝ) (e x : σ → ℝ) (t : ℝ) :
    (ReaderA.restrictLine f e x).eval t = MvPolynomial.eval (fun i => e i * t - x i) f := by
  rw [ReaderA.restrictLine, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom,
    MvPolynomial.eval₂_comp_left]
  have h1 : (Polynomial.evalRingHom t).comp (algebraMap ℝ (Polynomial ℝ)) = RingHom.id ℝ := by
    ext a; simp
  rw [h1]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Function.comp_def]
  rfl

/-- The point `t e - x`. -/
def linePt (x : ReaderA.Idx → ℝ) (t : ℝ) : ReaderA.Idx → ℝ := fun i => ReaderA.ePt i * t - x i

theorem Xof_linePt (x : ReaderA.Idx → ℝ) (t : ℝ) :
    ReaderB.Xof (linePt x t) = scalar (Fin 4) t - ReaderB.Xof x := by
  have h1 := Xof_ePt
  ext a b
  have hab := congrFun (congrFun h1 a) b
  simp only [ReaderB.Xof, ReaderB.symMat, Matrix.of_apply, linePt, Matrix.sub_apply,
    scalar_apply, diagonal_apply] at hab ⊢
  split_ifs at hab ⊢ <;> simp_all [Matrix.one_apply]

theorem Zof_ePt : ReaderB.Zof ReaderA.ePt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Zof_linePt (x : ReaderA.Idx → ℝ) (t : ℝ) :
    ReaderB.Zof (linePt x t) = scalar (Fin 4) t - ReaderB.Zof x := by
  have h1 := Zof_ePt
  ext a b
  have hab := congrFun (congrFun h1 a) b
  simp only [ReaderB.Zof, ReaderB.symMat, Matrix.of_apply, linePt, Matrix.sub_apply,
    scalar_apply, diagonal_apply] at hab ⊢
  split_ifs at hab ⊢ <;> simp_all [Matrix.one_apply]

theorem yof_linePt (x : ReaderA.Idx → ℝ) (t : ℝ) :
    ReaderB.yof (linePt x t) = -ReaderB.yof x := by
  funext k; simp [ReaderB.yof, linePt, ReaderA.ePt, ReaderA.toPoint]

theorem qMatrix_neg (y : Fin 3 → ℝ) : qMatrix (-y) = qMatrix y := by
  ext i j; simp only [qMatrix_apply', Pi.neg_apply]; split_ifs <;> ring

theorem phi_neg (y : Fin 3 → ℝ) (M : Mat 4 ℝ) : phi (-y) M = phi y M := by
  rw [phi_eq_phiQ, phi_eq_phiQ, qMatrix_neg]

theorem phi_smul (y : Fin 3 → ℝ) (c : ℝ) (M : Mat 4 ℝ) : phi y (c • M) = c • phi y M := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [phi, Matrix.trace, Matrix.mul_apply, Finset.mul_sum] <;> ring_nf <;>
    simp [Finset.mul_sum, mul_comm, mul_left_comm]

theorem Xof_symm (v : ReaderA.Idx → ℝ) : (ReaderB.Xof v)ᵀ = ReaderB.Xof v :=
  symmetricCoordinates_transpose (fun q => v (Sum.inl q))

theorem Zof_symm (v : ReaderA.Idx → ℝ) : (ReaderB.Zof v)ᵀ = ReaderB.Zof v :=
  symmetricCoordinates_transpose (fun q => v (Sum.inr (Sum.inl q)))

theorem adjugate_eq_smul_inv (A : Mat 4 ℝ) (hA : A.det ≠ 0) : A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hA, one_smul]

/-- Off `det X = 0`, `q = (det X)³ det(Z - Φ_y(X⁻¹))`. -/
theorem eval_q (q : MvPolynomial ReaderA.Idx ℝ) (hq : ReaderA.pPoly = ReaderA.detX * q)
    (v : ReaderA.Idx → ℝ) (hv : (ReaderB.Xof v).det ≠ 0) :
    MvPolynomial.eval v q = (ReaderB.Xof v).det ^ 3 *
      (ReaderB.Zof v - phi (ReaderB.yof v) (ReaderB.Xof v)⁻¹).det := by
  have h := (repQ_iff q).2 hq v
  unfold ReaderB.pfun at h
  rw [phiB_eq _ _ (by rw [Matrix.adjugate_transpose, Xof_symm]), adjugate_eq_smul_inv _ hv,
    phi_smul, ← smul_sub, Matrix.det_smul] at h
  simp only [Fintype.card_fin] at h
  have h4 : (ReaderB.Xof v).det ^ 4 = (ReaderB.Xof v).det ^ 3 * (ReaderB.Xof v).det := by ring
  rw [h4, mul_assoc, mul_comm ((ReaderB.Xof v).det), ← mul_assoc] at h
  exact mul_right_cancel₀ hv h

theorem scalar_sub_symm (M : Mat 4 ℝ) (hM : Mᵀ = M) (t : ℝ) :
    (scalar (Fin 4) t - M)ᵀ = scalar (Fin 4) t - M := by
  rw [Matrix.transpose_sub, hM, scalar_apply, diagonal_transpose]

/-- `t ↦ q(t e - x)` is the characteristic polynomial of the symmetric matrix `H(x)`. -/
theorem restrictLine_q_eq_charpoly (q : MvPolynomial ReaderA.Idx ℝ)
    (hq : ReaderA.pPoly = ReaderA.detX * q) (x : ReaderA.Idx → ℝ) (R : Mat 3 ℝ)
    (hR : qMatrix (ReaderB.yof x) = Rᵀ * R) :
    ReaderA.restrictLine q ReaderA.ePt x = (Hm R (ReaderB.Xof x) (ReaderB.Zof x)).charpoly := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hfin := Polynomial.finite_setOfPred_isRoot (ReaderB.Xof x).charpoly_monic.ne_zero
  refine Set.Infinite.mono ?_ hfin.infinite_compl
  intro t ht
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Polynomial.IsRoot.def, eval_charpoly] at ht
  simp only [Set.mem_setOf_eq]
  rw [eval_restrictLine, eval_charpoly]
  have hv := eval_q q hq (linePt x t) (by rw [Xof_linePt]; exact ht)
  change MvPolynomial.eval (linePt x t) q = _
  rw [hv, Xof_linePt, Zof_linePt, yof_linePt, phi_neg, det_sub_Hm R _ _ t ht]
  congr 2
  rw [phi_eq_sum _ R hR]
  rw [Matrix.transpose_nonsing_inv, scalar_sub_symm _ (Xof_symm x)]

/-! ### 5. `x ∈ Λ₊(q, e)` forces `X ⪰ 0` -/

/-- The test vector `(u, 0, 0, 0)` gives `wᵀ H w = uᵀ X u`. -/
theorem testVec_quad (R : Mat 3 ℝ) (X Z : Mat 4 ℝ) (u : Fin 4 → ℝ) :
    star (Sum.elim (fun ai : Fin 4 × Fin 3 => if ai.2 = 0 then u ai.1 else 0) (0 : Fin 4 → ℝ)) ⬝ᵥ
      (Hm R X Z *ᵥ Sum.elim (fun ai : Fin 4 × Fin 3 => if ai.2 = 0 then u ai.1 else 0) 0) =
      u ⬝ᵥ (X *ᵥ u) := by
  rw [star_trivial, Hm, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero,
    sumElim_dotProduct_sumElim, zero_dotProduct]
  simp [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply', Fin.sum_univ_three]

/-- If `x ∈ Λ₊(q, e)` then `X ⪰ 0`: otherwise `H(x)` has a negative eigenvalue, a negative root of
`t ↦ q(t e - x)`. -/
theorem psd_of_mem_hypCone (q : MvPolynomial ReaderA.Idx ℝ)
    (hq : ReaderA.pPoly = ReaderA.detX * q) (x : ReaderA.Idx → ℝ)
    (hx : x ∈ ReaderA.hypCone q ReaderA.ePt) : (ReaderB.Xof x).PosSemidef := by
  obtain ⟨R, hR⟩ := exists_qMatrix_eq (ReaderB.yof x)
  have hXH : (ReaderB.Xof x).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact Xof_symm x
  by_contra hX
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℝ, u ⬝ᵥ (ReaderB.Xof x *ᵥ u) < 0 := by
    by_contra h
    push_neg at h
    exact hX (PosSemidef.of_dotProduct_mulVec_nonneg hXH fun u => by simpa using h u)
  have hH := Hm_isHermitian R (ReaderB.Xof x) (ReaderB.Zof x) (Xof_symm x) (Zof_symm x)
  have hHnot : ¬ (Hm R (ReaderB.Xof x) (ReaderB.Zof x)).PosSemidef := by
    intro hP
    have h1 := hP.dotProduct_mulVec_nonneg
      (Sum.elim (fun ai : Fin 4 × Fin 3 => if ai.2 = 0 then u ai.1 else 0) 0)
    rw [testVec_quad] at h1
    linarith
  rw [hH.posSemidef_iff_eigenvalues_nonneg] at hHnot
  obtain ⟨i, hi⟩ : ∃ i, hH.eigenvalues i < 0 := by
    by_contra h
    push_neg at h
    exact hHnot fun i => h i
  have hroot : (ReaderA.restrictLine q ReaderA.ePt x).eval (hH.eigenvalues i) = 0 := by
    rw [restrictLine_q_eq_charpoly q hq x R hR, hH.charpoly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact absurd (hx _ hroot) (not_le.mpr hi)

/-! ### 6. `SameCone`, and the readings it closes -/

/-- **`SameCone`**: for every `q` with `p = det X · q`, `Λ₊(q, e) = Λ₊(p, e)`. -/
theorem sameCone : SameCone := by
  intro q hq
  ext x
  show x ∈ ReaderA.hypCone q ReaderA.ePt ↔ x ∈ ReaderA.hypCone ReaderA.pPoly ReaderA.ePt
  have hmul : ∀ t, (ReaderA.restrictLine ReaderA.pPoly ReaderA.ePt x).eval t =
      (ReaderB.Xof (linePt x t)).det * (ReaderA.restrictLine q ReaderA.ePt x).eval t := by
    intro t
    rw [eval_restrictLine, eval_restrictLine, hq, map_mul, eval_detX]
    rfl
  constructor
  · intro hx t ht
    rw [hmul] at ht
    rcases mul_eq_zero.mp ht with h | h
    · by_contra hneg
      push_neg at hneg
      have hP := psd_of_mem_hypCone q hq x hx
      rw [Xof_linePt] at h
      have hPD : (ReaderB.Xof x + (-t) • (1 : Mat 4 ℝ)).PosDef :=
        Matrix.PosDef.posSemidef_add hP (PosDef.one.smul (by linarith))
      have hpos := hPD.det_pos
      have heq : scalar (Fin 4) t - ReaderB.Xof x = -(ReaderB.Xof x + (-t) • (1 : Mat 4 ℝ)) := by
        ext i j
        simp only [scalar_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
          Matrix.smul_apply, diagonal_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [heq, det_neg] at h
      simp only [Fintype.card_fin] at h
      have : (ReaderB.Xof x + (-t) • (1 : Mat 4 ℝ)).det = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exact h'
      linarith
    · exact hx t h
  · intro hx t ht
    exact hx t (by rw [hmul, ht, mul_zero])

/-- Reader B, Corollary 1.2, same cone: closed. -/
theorem closure_B_cor12_same_cone : type_of% @ReaderB.reading_cor12_same_cone :=
  closure_B_cor12_same_cone_of sameCone

/-- Reader B, Corollary 1.2, not spectrahedral: closed. -/
theorem closure_B_cor12_not_spectrahedral : type_of% @ReaderB.reading_cor12_not_spectrahedral :=
  closure_B_cor12_not_spectrahedral_of sameCone

/-- Reader A, Corollary 1.2 (all six conjuncts): closed, from run 2026-12-12T0228Z's
`detX_divides` and `sameCone`. -/
theorem closure_A_cor_1_2 : type_of% @ReaderA.reading_cor_1_2 :=
  closure_A_cor_1_2_of detX_divides sameCone

/-! ### 7. The abstract (readers A and B): transport along `Idx ≃ Fin 23` -/

section TransportA
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem restrictLine_rename (σ : ι ≃ κ) (q : MvPolynomial ι ℝ) (e x : κ → ℝ) :
    ReaderA.restrictLine (MvPolynomial.rename σ q) e x = ReaderA.restrictLine q (e ∘ σ) (x ∘ σ) := by
  rw [ReaderA.restrictLine, ReaderA.restrictLine, MvPolynomial.aeval_rename]
  rfl

theorem mem_hypCone_rename (σ : ι ≃ κ) (q : MvPolynomial ι ℝ) (e x : κ → ℝ) :
    x ∈ ReaderA.hypCone (MvPolynomial.rename σ q) e ↔ x ∘ σ ∈ ReaderA.hypCone q (e ∘ σ) := by
  show (∀ t, _ → _) ↔ (∀ t, _ → _)
  rw [restrictLine_rename]

theorem isHyperbolicA_rename (σ : ι ≃ κ) (q : MvPolynomial ι ℝ) (e : ι → ℝ)
    (h : ReaderA.IsHyperbolic q e) : ReaderA.IsHyperbolic (MvPolynomial.rename σ q) (e ∘ σ.symm) := by
  obtain ⟨d, hd, hhom, he, hroots⟩ := h
  have hee : (e ∘ σ.symm) ∘ σ = e := by funext i; simp
  refine ⟨d, hd, hhom.rename_isHomogeneous, ?_, fun x z hz => ?_⟩
  · rw [MvPolynomial.eval_rename, hee]; exact he
  · rw [restrictLine_rename, hee] at hz; exact hroots _ z hz

theorem notSpecA_rename (σ : ι ≃ κ) (q : MvPolynomial ι ℝ) (e : ι → ℝ)
    (h : ¬ ReaderA.IsSpectrahedral (ReaderA.hypCone q e)) :
    ¬ ReaderA.IsSpectrahedral (ReaderA.hypCone (MvPolynomial.rename σ q) (e ∘ σ.symm)) := by
  rintro ⟨N, hN, A, hA, hK⟩
  apply h
  refine ⟨N, hN, fun j => A (σ j), fun j => hA _, ?_⟩
  ext x
  have hee : (e ∘ σ.symm) ∘ σ = e := by funext i; simp
  have hx : (x ∘ σ.symm) ∘ σ = x := by funext i; simp
  have h1 := mem_hypCone_rename σ q (e ∘ σ.symm) (x ∘ σ.symm)
  rw [hee, hx, hK] at h1
  rw [← h1, Set.mem_setOf_eq, Set.mem_setOf_eq]
  have hsum : ∑ i, (x ∘ σ.symm) i • A i = ∑ j, x j • A (σ j) := by
    rw [← Equiv.sum_comp σ]; simp
  rw [hsum]

end TransportA

theorem card_idxA : Fintype.card ReaderA.Idx = 23 := by decide

/-- Reader A, the abstract: closed (Corollary 1.2 moved to `Fin 23`). -/
theorem closure_A_abstract : type_of% @ReaderA.reading_abstract := by
  obtain ⟨q, -, hhom, hhyp, -, -, hns⟩ := closure_A_cor_1_2
  let σ : ReaderA.Idx ≃ Fin 23 := Fintype.equivFinOfCardEq card_idxA
  exact ⟨MvPolynomial.rename σ q, hhom.rename_isHomogeneous, ReaderA.ePt ∘ σ.symm,
    isHyperbolicA_rename σ q _ hhyp, notSpecA_rename σ q _ hns⟩

section TransportB
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem rootPoly_rename (σ : ι ≃ κ) (q : MvPolynomial ι ℝ) (e x : κ → ℝ) :
    ReaderB.rootPoly (MvPolynomial.rename σ q) e x = ReaderB.rootPoly q (e ∘ σ) (x ∘ σ) := by
  rw [ReaderB.rootPoly, ReaderB.rootPoly, MvPolynomial.aeval_rename]
  rfl

theorem isHyperbolicB_rename (σ : ι ≃ κ) (q : MvPolynomial ι ℝ) (d : ℕ) (e : ι → ℝ)
    (h : ReaderB.IsHyperbolic q d e) :
    ReaderB.IsHyperbolic (MvPolynomial.rename σ q) d (e ∘ σ.symm) := by
  obtain ⟨hd, hhom, he, hs⟩ := h
  have hee : (e ∘ σ.symm) ∘ σ = e := by funext i; simp
  refine ⟨hd, hhom.rename_isHomogeneous, ?_, fun x => ?_⟩
  · rw [MvPolynomial.eval_rename, hee]; exact he
  · rw [rootPoly_rename, hee]; exact hs _

theorem notSpecB_rename (σ : ι ≃ κ) (q : MvPolynomial ι ℝ) (e : ι → ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ L : (ι → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ,
      (∀ x, (L x).IsSymm) → ReaderB.closedCone q e ≠ {x | (L x).PosSemidef}) :
    ¬ ReaderB.IsSpectrahedral (ReaderB.closedCone (MvPolynomial.rename σ q) (e ∘ σ.symm)) := by
  rintro ⟨N, hN, L, hL, hK⟩
  refine h N hN (L ∘ₗ LinearMap.funLeft ℝ ℝ σ.symm) (fun x => hL _) ?_
  ext x
  have hee : (e ∘ σ.symm) ∘ σ = e := by funext i; simp
  have hx : (x ∘ σ.symm) ∘ σ = x := by funext i; simp
  have h1 : x ∘ σ.symm ∈ ReaderB.closedCone (MvPolynomial.rename σ q) (e ∘ σ.symm) ↔
      x ∈ ReaderB.closedCone q e := by
    show (∀ t ∈ _, _) ↔ (∀ t ∈ _, _)
    rw [rootPoly_rename, hee, hx]
  rw [← h1, hK]
  rfl

end TransportB

theorem card_amb : Fintype.card ReaderB.Amb = 23 := by decide

/-- Reader B, the abstract: closed. -/
theorem closure_B_abstract : type_of% @ReaderB.reading_abstract := by
  obtain ⟨Q, hQ, -⟩ := closure_B_cor12_exists_homogeneous
  let σ : ReaderB.Amb ≃ Fin 23 := Fintype.equivFinOfCardEq card_amb
  exact ⟨MvPolynomial.rename σ Q, ReaderB.eAmb ∘ σ.symm,
    isHyperbolicB_rename σ Q 16 _ (closure_B_cor12_hyperbolic Q hQ),
    notSpecB_rename σ Q _ (closure_B_cor12_not_spectrahedral Q hQ)⟩

/-! ### 8. Reader C: Corollary 1.2 and the abstract on `VS = Sym⁴ × Sym⁴ × ℝ³` -/

/-- Reader C's point in reader A's coordinates. -/
def wA (v : ReaderC.VS) : ReaderA.Idx → ℝ := coordinates (SC v) ∘ eA.symm

theorem wA_lin (t : ℝ) (v w : ReaderC.VS) : wA (t • v - w) = fun i => t * wA v i - wA w i := by
  funext i
  show coordL (SC (t • v - w)) (eA.symm i) = _
  rw [SC_sub, SC_smul, map_sub, map_smul]
  rfl

theorem wA_eVec : wA ReaderC.eVec = ReaderA.ePt := by
  funext i
  show coordinates basePoint (eA.symm i) = _
  rw [← ePt_comp, Equiv.apply_symm_apply]

theorem wA_line (t : ℝ) (v : ReaderC.VS) :
    wA (t • ReaderC.eVec - v) = fun i => ReaderA.ePt i * t - wA v i := by
  rw [wA_lin, wA_eVec]; funext i; ring

theorem eval_pPoly_wA (v : ReaderC.VS) : MvPolynomial.eval (wA v) ReaderA.pPoly = ReaderC.pFun v := by
  rw [pPoly_eq, MvPolynomial.eval_rename, pFun_eq]
  refine congrArg (fun f => MvPolynomial.eval f polynomial) (funext fun i => ?_)
  simp [wA]

theorem Xof_wA (v : ReaderC.VS) : ReaderB.Xof (wA v) = (v.1 : Mat 4 ℝ) := by
  have h : ReaderB.Xof (wA v) = symmetricCoordinates (fun ij => (v.1 : Mat 4 ℝ) ij.1.1 ij.1.2) := rfl
  rw [h, symmetricCoordinates_of_symm _ v.1.2]

/-- The quotient `q` (any polynomial with `p = det X · q`; it is unique). -/
noncomputable def qA : MvPolynomial ReaderA.Idx ℝ := Classical.choose detX_divides

theorem hqA : ReaderA.pPoly = ReaderA.detX * qA := Classical.choose_spec detX_divides

/-- Reader C's `q`: `q` at the coordinates of the point. -/
noncomputable def qC (v : ReaderC.VS) : ℝ := MvPolynomial.eval (wA v) qA

theorem qC_extends (v : ReaderC.VS) (hv : (v.1 : Mat 4 ℝ).det ≠ 0) :
    qC v = ReaderC.pFun v / (v.1 : Mat 4 ℝ).det := by
  rw [← eval_pPoly_wA, hqA, map_mul, eval_detX, Xof_wA]
  unfold qC
  field_simp

theorem qC_homogeneous : ReaderC.IsHomogeneousOfDegree qC 16 := by
  intro c v
  have : wA (c • v) = c • wA v := by
    funext i
    show coordL (SC (c • v)) (eA.symm i) = c * coordL (SC v) (eA.symm i)
    rw [SC_smul, map_smul]
    rfl
  unfold qC
  rw [this]
  exact eval_smul_of_isHomogeneous (quotient_props qA hqA).1 c _

theorem qC_polynomial_in_23 : ReaderC.IsPolynomialFunctionIn 23 qC := by
  refine ⟨vsCoord.trans (LinearEquiv.funCongrLeft ℝ ℝ eF.symm),
    MvPolynomial.rename (eF ∘ eA.symm) qA, fun v => ?_⟩
  rw [MvPolynomial.eval_rename]
  unfold qC
  refine congrArg (fun f => MvPolynomial.eval f qA) (funext fun i => ?_)
  show coordinates (SC v) (eA.symm i) = coordinates (SC v) (eF.symm (eF (eA.symm i)))
  rw [Equiv.symm_apply_apply]

theorem qC_eVec : qC ReaderC.eVec = 1 := by
  unfold qC; rw [wA_eVec]; exact (quotient_props qA hqA).2.1

theorem qC_line (v : ReaderC.VS) (t : ℝ) :
    (ReaderA.restrictLine qA ReaderA.ePt (wA v)).eval t = qC (t • ReaderC.eVec - v) := by
  rw [eval_restrictLine]; unfold qC; rw [wA_line]

theorem pFun_line' (v : ReaderC.VS) (t : ℝ) :
    (ReaderA.restrictLine ReaderA.pPoly ReaderA.ePt (wA v)).eval t =
      ReaderC.pFun (t • ReaderC.eVec - v) := by
  rw [eval_restrictLine, ← eval_pPoly_wA, wA_line]

theorem qC_hyperbolic : ReaderC.IsHyperbolic qC 16 ReaderC.eVec := by
  refine ⟨by norm_num, qC_homogeneous, ⟨23, qC_polynomial_in_23⟩, by rw [qC_eVec]; exact one_ne_zero,
    fun v => ⟨ReaderA.restrictLine qA ReaderA.ePt (wA v), qC_line v, fun z hz => ?_⟩⟩
  rw [Polynomial.eval_map, ← Polynomial.aeval_def] at hz
  exact quotient_hyperbolic qA hqA (wA v) z hz

/-- Reader C's cone through a real-rooted polynomial on reader A's coordinates. -/
theorem mem_HypCone_iff' (g : ReaderC.VS → ℝ) (f : MvPolynomial ReaderA.Idx ℝ) (v : ReaderC.VS)
    (hg : ∀ t, (ReaderA.restrictLine f ReaderA.ePt (wA v)).eval t = g (t • ReaderC.eVec - v))
    (hreal : ∀ z : ℂ, Polynomial.aeval z (ReaderA.restrictLine f ReaderA.ePt (wA v)) = 0 →
      z.im = 0) :
    v ∈ ReaderC.HypCone g ReaderC.eVec ↔ wA v ∈ ReaderA.hypCone f ReaderA.ePt := by
  constructor
  · rintro ⟨U, hU, hroots⟩ t ht
    have hUe : U = ReaderA.restrictLine f ReaderA.ePt (wA v) :=
      Polynomial.funext fun t => by rw [hU t, hg]
    subst hUe
    have := hroots (algebraMap ℝ ℂ t) (by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ht, map_zero])
    simpa using this
  · intro h
    refine ⟨ReaderA.restrictLine f ReaderA.ePt (wA v), hg, fun z hz => ?_⟩
    rw [Polynomial.eval_map, ← Polynomial.aeval_def] at hz
    have him := hreal z hz
    have hz' : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [him])
    rw [hz', Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hz
    exact h z.re ((algebraMap ℝ ℂ).injective (by rw [hz, map_zero]))

theorem HypCone_qC : ReaderC.HypCone qC ReaderC.eVec = ReaderC.HypCone ReaderC.pFun ReaderC.eVec := by
  ext v
  rw [mem_HypCone_iff' qC qA v (qC_line v) (quotient_hyperbolic qA hqA (wA v)),
    mem_HypCone_iff' ReaderC.pFun ReaderA.pPoly v (pFun_line' v)
      (fun z hz => by rw [restrictA] at hz; exact lineP_real _ z hz),
    sameCone qA hqA]
  rfl

/-- Reader C, Corollary 1.2: closed. -/
theorem closure_C_cor1_2 : type_of% @ReaderC.reading_cor1_2 :=
  ⟨qC, qC_extends, qC_homogeneous, qC_hyperbolic, qC_eVec, HypCone_qC,
    by rw [HypCone_qC]; exact closure_C_not_spectrahedral_cone⟩

/-- Reader C, the abstract: closed. -/
theorem closure_C_abstract : type_of% @ReaderC.reading_abstract :=
  ⟨qC, qC_polynomial_in_23, qC_homogeneous, ReaderC.eVec, qC_hyperbolic,
    by rw [HypCone_qC]; exact closure_C_not_spectrahedral_cone⟩

end HyperbolicSameCone

#print axioms HyperbolicSameCone.sameCone
#print axioms HyperbolicSameCone.closure_B_cor12_same_cone
#print axioms HyperbolicSameCone.closure_B_cor12_not_spectrahedral
#print axioms HyperbolicSameCone.closure_A_cor_1_2
#print axioms HyperbolicSameCone.closure_A_abstract
#print axioms HyperbolicSameCone.closure_B_abstract
#print axioms HyperbolicSameCone.closure_C_cor1_2
#print axioms HyperbolicSameCone.closure_C_abstract
