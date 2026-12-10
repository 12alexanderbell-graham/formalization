import Closure.HarmonicDimLib
-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T0628Z/O/harmonicdim/closure/DivBridge.lean with `import Closure.HarmonicDim` replaced by
-- `import Closure.HarmonicDimLib` (the same closure over OpenAI's library instead of the comparator challenge).

/-!
# `DivergenceFormBridge` (family `harmonicdim`, run 2026-12-03T0628Z)

Proves the closure's named bridge `HarmonicdimClosure.DivergenceFormBridge`: for a smooth metric `g`
and smooth `u`, the divergence form `(det g)^{-1/2} ∂_i((det g)^{1/2} g^{ij} ∂_j u)` equals the frozen
`laplaceBeltrami g u` (trace of the covariant Hessian). Ingredients, all proved here:
* `cd_det` (Jacobi's formula in coordinates): `∂_i det M = ∑_{l,j} adj(M)_{lj} ∂_i M_{jl}`, from
  `Matrix.det_apply` and the product rule, the cofactor sum being `det (updateCol M l _)` = Cramer.
* `cd_inv`: `∂_i (M⁻¹) = -M⁻¹ (∂_i M) M⁻¹`, from `M⁻¹ M = 1` and the product rule.
* `cd_sqrt_det`: `∂_i √det g = ½ √det g · tr(g⁻¹ ∂_i g)`.
* `alg_identity`: the remaining finite-sum identity (symmetry of `g` and `g⁻¹`).
Then readers B and C are closed with the bridge discharged (`*_uncond`).
-/

namespace HarmonicdimClosure

open OAI.HarmonicCounterexample
open scoped ContDiff

section CoordCalculus

variable {n : ℕ}

theorem cd_of_hasFDerivAt {f : Space n → ℝ} {f' : Space n →L[ℝ] ℝ} {x : Space n}
    (h : HasFDerivAt f f' x) (i : Fin n) : coordDeriv i f x = f' (Pi.single i 1) := by
  unfold coordDeriv; rw [h.fderiv]

theorem cd_const (c : ℝ) (x : Space n) (i : Fin n) : coordDeriv i (fun _ => c) x = 0 := by
  rw [cd_of_hasFDerivAt (hasFDerivAt_const c x)]; rfl

theorem hasFDerivAt_mul_fun {f h : Space n → ℝ} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) :
    HasFDerivAt (fun y => f y * h y) (f x • fderiv ℝ h x + h x • fderiv ℝ f x) x := by
  first
  | exact hf.hasFDerivAt.fun_mul hh.hasFDerivAt
  | exact hf.hasFDerivAt.mul hh.hasFDerivAt

theorem diffAt_mul {f h : Space n → ℝ} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) : DifferentiableAt ℝ (fun y => f y * h y) x :=
  (hasFDerivAt_mul_fun hf hh).differentiableAt

theorem cd_mul {f h : Space n → ℝ} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordDeriv i (fun y => f y * h y) x = f x * coordDeriv i h x + h x * coordDeriv i f x := by
  rw [cd_of_hasFDerivAt (hasFDerivAt_mul_fun hf hh)]
  simp [coordDeriv]

theorem hasFDerivAt_sum_fun {ι : Type*} (s : Finset ι) {f : ι → Space n → ℝ} {x : Space n}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    HasFDerivAt (fun y => ∑ k ∈ s, f k y) (∑ k ∈ s, fderiv ℝ (f k) x) x := by
  first
  | exact HasFDerivAt.fun_sum fun k hk => (hf k hk).hasFDerivAt
  | exact HasFDerivAt.sum fun k hk => (hf k hk).hasFDerivAt

theorem diffAt_sum {ι : Type*} (s : Finset ι) {f : ι → Space n → ℝ} {x : Space n}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    DifferentiableAt ℝ (fun y => ∑ k ∈ s, f k y) x :=
  (hasFDerivAt_sum_fun s hf).differentiableAt

theorem cd_sum {ι : Type*} (s : Finset ι) {f : ι → Space n → ℝ} {x : Space n}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    coordDeriv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, coordDeriv i (f k) x := by
  rw [cd_of_hasFDerivAt (hasFDerivAt_sum_fun s hf)]
  simp [coordDeriv]

theorem cd_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → Space n → ℝ} {x : Space n}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    DifferentiableAt ℝ (fun y => ∏ k ∈ s, f k y) x ∧
    coordDeriv i (fun y => ∏ k ∈ s, f k y) x =
      ∑ k ∈ s, (∏ j ∈ s.erase k, f j x) * coordDeriv i (f k) x := by
  have H : HasFDerivAt (fun y => ∏ k ∈ s, f k y)
      (∑ k ∈ s, (∏ j ∈ s.erase k, f j x) • fderiv ℝ (f k) x) x := by
    first
    | exact HasFDerivAt.finsetProd fun k hk => (hf k hk).hasFDerivAt
    | exact HasFDerivAt.finset_prod fun k hk => (hf k hk).hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  rw [cd_of_hasFDerivAt H]
  simp [coordDeriv]

/-- Cofactor expansion of a column-updated determinant (Cramer). -/
theorem det_updateCol_adj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) (c : Fin m → ℝ) :
    (M.updateCol l c).det = ∑ j, M.adjugate l j * c j := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct]

theorem det_updateCol_perm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) (c : Fin m → ℝ) :
    (M.updateCol l c).det = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((∏ k ∈ Finset.univ.erase l, M (σ k) k) * c (σ l)) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), Matrix.updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)

/-- Jacobi's formula, coordinate form: `∂_i det M = ∑_{l,j} adj(M)_{lj} ∂_i M_{jl}`. -/
theorem cd_det {m : ℕ} {M : Space n → Matrix (Fin m) (Fin m) ℝ} {x : Space n}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x) (i : Fin n) :
    coordDeriv i (fun y => (M y).det) x =
      ∑ l, ∑ j, (M x).adjugate l j * coordDeriv i (fun y => M y j l) x := by
  have e : (fun y => (M y).det) = fun y => ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ l, M y (σ l) l := by
    funext y; simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hP := fun σ : Equiv.Perm (Fin m) =>
    cd_prod (x := x) Finset.univ (f := fun l y => M y (σ l) l) (fun l _ => hM _ _) i
  rw [e, cd_sum _ (fun σ _ => diffAt_mul (differentiableAt_const _) (hP σ).1)]
  rw [Finset.sum_congr rfl fun σ _ => by
    rw [cd_mul (differentiableAt_const _) (hP σ).1, (hP σ).2, cd_const, mul_zero, add_zero]]
  rw [Finset.sum_congr rfl fun l _ =>
    (det_updateCol_adj (M x) l (fun j => coordDeriv i (fun y => M y j l) x)).symm]
  simp only [det_updateCol_perm, Finset.mul_sum]
  exact Finset.sum_comm

/-- Derivative of the inverse: `∂_i (M⁻¹) = -M⁻¹ (∂_i M) M⁻¹`. -/
theorem cd_inv {m : ℕ} {M : Space n → Matrix (Fin m) (Fin m) ℝ} {x : Space n}
    (hM : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x)
    (hI : ∀ a b, DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) x)
    (hU : ∀ y, IsUnit (M y).det) (i : Fin n) :
    Matrix.of (fun a b => coordDeriv i (fun y => (M y)⁻¹ a b) x) =
      -((M x)⁻¹ * Matrix.of (fun a b => coordDeriv i (fun y => M y a b) x) * (M x)⁻¹) := by
  set P := Matrix.of (fun a b => coordDeriv i (fun y => (M y)⁻¹ a b) x)
  set Q := Matrix.of (fun a b => coordDeriv i (fun y => M y a b) x)
  have h1 : P * M x + (M x)⁻¹ * Q = 0 := by
    refine Matrix.ext fun a c => ?_
    have hc : (fun y => ∑ b, (M y)⁻¹ a b * M y b c) = fun _ => (1 : Matrix (Fin m) (Fin m) ℝ) a c :=
      funext fun y => by rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (hU y)]
    have h : coordDeriv i (fun y => ∑ b, (M y)⁻¹ a b * M y b c) x =
        coordDeriv i (fun _ => (1 : Matrix (Fin m) (Fin m) ℝ) a c) x := by rw [hc]
    rw [cd_sum _ (fun b _ => diffAt_mul (hI a b) (hM b c)), cd_const] at h
    simp only [cd_mul (hI _ _) (hM _ _)] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
    simp only [P, Q, Matrix.of_apply]
    rw [← Finset.sum_add_distrib, ← h]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : P * M x = -((M x)⁻¹ * Q) := eq_neg_of_add_eq_zero_left h1
  calc P = P * (M x * (M x)⁻¹) := by rw [Matrix.mul_nonsing_inv _ (hU x), Matrix.mul_one]
    _ = (P * M x) * (M x)⁻¹ := by rw [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.neg_mul]

end CoordCalculus

section Metric

variable {n : ℕ}

theorem adjugate_eq_det_smul_inv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (h : M.det ≠ 0) :
    M.adjugate = M.det • M⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ h, one_smul]

/-- `∂_i √det g = ½ √det g · tr(g⁻¹ ∂_i g)`. -/
theorem cd_sqrt_det (g : SmoothMetric n) (x : Space n) (i : Fin n) :
    coordDeriv i (fun y => Real.sqrt (g.coeff y).det) x =
      Real.sqrt (g.coeff x).det *
        (∑ k, ∑ j, (g.coeff x)⁻¹ k j * coordDeriv i (fun y => g.coeff y j k) x) / 2 := by
  have hD : DifferentiableAt ℝ (fun y => (g.coeff y).det) x :=
    diff_of_smooth (contDiff_det' g.smooth) x
  have hpos := det_pos' g x
  have H : HasFDerivAt (fun y => Real.sqrt (g.coeff y).det)
      ((1 / (2 * Real.sqrt (g.coeff x).det)) • fderiv ℝ (fun y => (g.coeff y).det) x) x :=
    hD.hasFDerivAt.sqrt hpos.ne'
  rw [cd_of_hasFDerivAt H]
  have e1 : ((1 / (2 * Real.sqrt (g.coeff x).det)) • fderiv ℝ (fun y => (g.coeff y).det) x)
      (Pi.single i 1) = (1 / (2 * Real.sqrt (g.coeff x).det)) *
        coordDeriv i (fun y => (g.coeff y).det) x := rfl
  rw [e1, cd_det (fun a b => diff_of_smooth (g.smooth a b) x),
    adjugate_eq_det_smul_inv _ hpos.ne']
  set T := ∑ k, ∑ j, (g.coeff x)⁻¹ k j * coordDeriv i (fun y => g.coeff y j k) x
  have e2 : (∑ l, ∑ j, ((g.coeff x).det • (g.coeff x)⁻¹) l j *
      coordDeriv i (fun y => g.coeff y j l) x) = (g.coeff x).det * T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e2]
  have hS : Real.sqrt (g.coeff x).det * Real.sqrt (g.coeff x).det = (g.coeff x).det :=
    Real.mul_self_sqrt hpos.le
  have hSpos : 0 < Real.sqrt (g.coeff x).det := Real.sqrt_pos.2 hpos
  calc 1 / (2 * Real.sqrt (g.coeff x).det) * ((g.coeff x).det * T)
      = 1 / (2 * Real.sqrt (g.coeff x).det) *
          ((Real.sqrt (g.coeff x).det * Real.sqrt (g.coeff x).det) * T) := by rw [hS]
    _ = Real.sqrt (g.coeff x).det * T / 2 := by field_simp

theorem inv_symm (g : SmoothMetric n) (x : Space n) (a b : Fin n) :
    (g.coeff x)⁻¹ a b = (g.coeff x)⁻¹ b a := by
  have hT : Matrix.transpose (g.coeff x) = g.coeff x := by
    ext i j; exact coeff_symm g x j i
  have := congrFun (congrFun (Matrix.transpose_nonsing_inv (g.coeff x)) b) a
  rw [hT, Matrix.transpose_apply] at this
  exact this

end Metric

/-- The finite-sum identity left after the calculus (`A = g⁻¹`, `Q i a b = ∂_i g_{ab}`). -/
theorem alg_identity {n : ℕ} (A : Fin n → Fin n → ℝ) (Q : Fin n → Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (du : Fin n → ℝ) (hA : ∀ a b, A a b = A b a)
    (hQ : ∀ i a b, Q i a b = Q i b a) :
    ∑ i, ((∑ k, ∑ j, A k j * Q i j k) / 2 * ∑ j, A i j * du j +
      ∑ j, (A i j * H i j + du j * -(∑ c, (∑ d, A i d * Q i d c) * A c j)))
    = ∑ i, ∑ j, A i j *
      (H i j - ∑ k, ((1 / 2 : ℝ) * ∑ l, A k l * (Q i j l + Q j i l - Q l i j)) * du k) := by
  have hP1 : ∑ i, (∑ k, ∑ j, A k j * Q i j k) / 2 * ∑ j, A i j * du j =
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * Q l i j * du k) / 2 := by
    have e1 : ∀ i, (∑ k, ∑ j, A k j * Q i j k) / 2 * ∑ j, A i j * du j =
        (∑ k, ∑ j, ∑ m, A k j * Q i j k * (A i m * du m)) / 2 := by
      intro i
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.sum_div]
    congr 1
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hA i m, hQ i j k]; ring
  have hP2 : ∑ i, ∑ j, du j * (∑ c, (∑ d, A i d * Q i d c) * A c j) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * Q i j l * du k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ j, du j * (∑ c, (∑ d, A i d * Q i d c) * A c j) =
        ∑ c, ∑ d, A i d * A j c * Q i d c * du j := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hA c j]; ring
    rw [Finset.sum_congr rfl fun j _ => e j]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  have hR : ∑ i, ∑ j, A i j *
      (∑ k, ((1 / 2 : ℝ) * ∑ l, A k l * (Q i j l + Q j i l - Q l i j)) * du k) =
      (1 / 2 : ℝ) * ((∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * Q i j l * du k) +
        (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * Q j i l * du k) -
        (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * Q l i j * du k)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hY : (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * Q j i l * du k) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * Q i j l * du k := by
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hA i j]
  have hL : ∑ i, ((∑ k, ∑ j, A k j * Q i j k) / 2 * ∑ j, A i j * du j +
      ∑ j, (A i j * H i j + du j * -(∑ c, (∑ d, A i d * Q i d c) * A c j))) =
      (∑ i, (∑ k, ∑ j, A k j * Q i j k) / 2 * ∑ j, A i j * du j) +
      (∑ i, ∑ j, A i j * H i j) - ∑ i, ∑ j, du j * (∑ c, (∑ d, A i d * Q i d c) * A c j) := by
    simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hRHS : ∑ i, ∑ j, A i j *
      (H i j - ∑ k, ((1 / 2 : ℝ) * ∑ l, A k l * (Q i j l + Q j i l - Q l i j)) * du k) =
      (∑ i, ∑ j, A i j * H i j) - ∑ i, ∑ j, A i j *
      (∑ k, ((1 / 2 : ℝ) * ∑ l, A k l * (Q i j l + Q j i l - Q l i j)) * du k) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hL, hRHS, hP1, hP2, hR, hY]
  ring

/-- **The divergence-form bridge** (Jacobi's formula + derivative of the inverse). -/
theorem divergenceFormBridge : DivergenceFormBridge := by
  intro n g u hu x
  have hDpos := det_pos' g x
  have hSpos : 0 < Real.sqrt (g.coeff x).det := Real.sqrt_pos.2 hDpos
  have hdu : ∀ j, Differentiable ℝ (coordDeriv j u) := fun j =>
    diff_of_smooth (contDiff_coordDeriv hu j)
  have hAd : ∀ a b, DifferentiableAt ℝ (fun y => (g.coeff y)⁻¹ a b) x := fun a b =>
    diff_of_smooth (contDiff_inv_entry g a b) x
  have hGd : ∀ a b, DifferentiableAt ℝ (fun y => g.coeff y a b) x := fun a b =>
    diff_of_smooth (g.smooth a b) x
  have hU : ∀ y, IsUnit (g.coeff y).det := fun y => (det_pos' g y).ne'.isUnit
  have hinv : ∀ i a b, coordDeriv i (fun y => (g.coeff y)⁻¹ a b) x =
      -(∑ c, (∑ d, (g.coeff x)⁻¹ a d * coordDeriv i (fun y => g.coeff y d c) x) *
        (g.coeff x)⁻¹ c b) := by
    intro i a b
    have h := congrFun (congrFun (cd_inv hGd hAd hU i) a) b
    simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply] at h
    exact h
  have hflux : ∀ i, coordDeriv i (fun y => Real.sqrt (g.coeff y).det *
      ∑ j, (g.coeff y)⁻¹ i j * coordDeriv j u y) x =
      Real.sqrt (g.coeff x).det *
        ((∑ k, ∑ j, (g.coeff x)⁻¹ k j * coordDeriv i (fun y => g.coeff y j k) x) / 2 *
          ∑ j, (g.coeff x)⁻¹ i j * coordDeriv j u x +
        ∑ j, ((g.coeff x)⁻¹ i j * coordDeriv i (coordDeriv j u) x +
          coordDeriv j u x * coordDeriv i (fun y => (g.coeff y)⁻¹ i j) x)) := by
    intro i
    have hsum : DifferentiableAt ℝ (fun y => ∑ j, (g.coeff y)⁻¹ i j * coordDeriv j u y) x :=
      diffAt_sum _ fun j _ => diffAt_mul (hAd i j) (hdu j x)
    rw [cd_mul (diff_of_smooth (contDiff_sqrt_det g) x) hsum,
      cd_sum _ (fun j _ => diffAt_mul (hAd i j) (hdu j x)), cd_sqrt_det]
    simp only [cd_mul (hAd _ _) (hdu _ x)]
    ring
  rw [Finset.sum_congr rfl fun i _ => hflux i, ← Finset.mul_sum, ← mul_assoc,
    one_div_mul_cancel hSpos.ne', one_mul]
  simp only [hinv]
  unfold laplaceBeltrami christoffel
  exact alg_identity (fun a b => (g.coeff x)⁻¹ a b)
    (fun i a b => coordDeriv i (fun y => g.coeff y a b) x)
    (fun i j => coordDeriv i (coordDeriv j u) x) (fun k => coordDeriv k u x)
    (fun a b => inv_symm g x a b)
    (fun i a b => by
      show coordDeriv i (fun y => g.coeff y a b) x = coordDeriv i (fun y => g.coeff y b a) x
      rw [show (fun y => g.coeff y a b) = fun y => g.coeff y b a from
        funext fun y => coeff_symm g y a b])

/-! ## Readers B and C with the bridge discharged -/

theorem closure_C_reader_main_uncond : type_of% @ReaderC.reader_main :=
  closure_C_reader_main divergenceFormBridge

theorem closure_C_reader_abstract_uncond : type_of% @ReaderC.reader_abstract :=
  closure_C_reader_abstract divergenceFormBridge

theorem closure_C_reader_n16_k50000_uncond (h16 : MainClaimAt 16 50000) :
    type_of% @ReaderC.reader_n16_k50000 :=
  closure_C_reader_n16_k50000 divergenceFormBridge h16

theorem closure_B_readingMain_uncond : type_of% @ReaderB.readingMain :=
  closure_B_readingMain divergenceFormBridge

theorem closure_B_readingAbstract_uncond : type_of% @ReaderB.readingAbstract :=
  closure_B_readingAbstract divergenceFormBridge

theorem closure_B_reading_n16_k50000_uncond (h16 : MainClaimAt 16 50000) :
    type_of% @ReaderB.reading_n16_k50000 :=
  closure_B_reading_n16_k50000 divergenceFormBridge h16

end HarmonicdimClosure

#print axioms HarmonicdimClosure.cd_det
#print axioms HarmonicdimClosure.cd_inv
#print axioms HarmonicdimClosure.cd_sqrt_det
#print axioms HarmonicdimClosure.alg_identity
#print axioms HarmonicdimClosure.divergenceFormBridge
#print axioms HarmonicdimClosure.closure_C_reader_main_uncond
#print axioms HarmonicdimClosure.closure_C_reader_abstract_uncond
#print axioms HarmonicdimClosure.closure_C_reader_n16_k50000_uncond
#print axioms HarmonicdimClosure.closure_B_readingMain_uncond
#print axioms HarmonicdimClosure.closure_B_readingAbstract_uncond
#print axioms HarmonicdimClosure.closure_B_reading_n16_k50000_uncond
