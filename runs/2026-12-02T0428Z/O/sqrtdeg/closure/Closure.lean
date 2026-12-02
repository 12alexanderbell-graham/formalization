import Readings.sqrtdeg
import ComparatorChallenges.SquareRootDegree

/-! # Target O, family O87 (scope document 192): Theorem 1.1 (both displays) of readers A, B, C closed against the
frozen statement `OAI.SquareRootDegree.main` (run 2026-12-02T0428Z).

Links: the frozen cube is `Fin n → Bool` with `true ↦ -1`; readers A and B use `Fin n → ℤˣ`, reader C `Fin n → Bool`
with `true ↦ +1`. A coordinatewise bijection carrying the frozen sign to the reader's (`toUnits`, resp. `not`) carries
every Fourier coefficient of a frozen function to the same coefficient of the transported function (`coeff_*`), so
degrees, linear sums and absolute linear sums agree. Boolean (values ±1) and nonconstant are preserved. The frozen
second clause (`¬ BddAbove`) gives each reader's second display (A, B: the same set; B, C: "every M is exceeded"). -/

open OAI.SquareRootDegree

namespace TargetO.SqrtDeg

variable {n : ℕ}

/-! ## The ℤˣ cube (readers A and B) -/

def toU (b : Bool) : ℤˣ := if b then -1 else 1
def ofU (u : ℤˣ) : Bool := decide (u = -1)

theorem ofU_toU (b : Bool) : ofU (toU b) = b := by cases b <;> decide

theorem toU_ofU (u : ℤˣ) : toU (ofU u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

def cubeEquiv : Cube (Fin n) ≃ (Fin n → ℤˣ) where
  toFun x i := toU (x i)
  invFun y i := ofU (y i)
  left_inv x := funext fun i => ofU_toU (x i)
  right_inv y := funext fun i => toU_ofU (y i)

theorem sign_toU (b : Bool) : (((toU b : ℤˣ) : ℤ) : ℝ) = sign b := by cases b <;> simp [toU, sign]

/-- The transported Boolean function. -/
noncomputable def boolU (f : Cube (Fin n) → ℝ) : (Fin n → ℤˣ) → ℤˣ := fun y => if f (cubeEquiv.symm y) = -1 then -1 else 1

theorem toReal_boolU {f : Cube (Fin n) → ℝ} (hf : IsBoolean f) (y : Fin n → ℤˣ) :
    (((boolU f y : ℤˣ) : ℤ) : ℝ) = f (cubeEquiv.symm y) := by
  unfold boolU
  rcases hf (cubeEquiv.symm y) with h | h
  · rw [if_pos h, h]; simp
  · have : f (cubeEquiv.symm y) ≠ -1 := by rw [h]; norm_num
    rw [if_neg this, h]; simp

theorem sum_cubeU (F : (Fin n → ℤˣ) → ℝ) : ∑ y, F y = ∑ x : Cube (Fin n), F (cubeEquiv x) :=
  (Fintype.sum_equiv cubeEquiv _ _ (fun _ => rfl)).symm

theorem card_cube : (Fintype.card (Cube (Fin n)) : ℝ) = 2 ^ n := by simp

theorem coeff_A {f : Cube (Fin n) → ℝ} (hf : IsBoolean f) (S : Finset (Fin n)) :
    ReaderA.fourier (ReaderA.toReal (boolU f)) S = OAI.SquareRootDegree.fourierCoeff f S := by
  unfold ReaderA.fourier ReaderA.toReal ReaderA.signReal OAI.SquareRootDegree.fourierCoeff average character
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_units_int, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_inv_mul]
  congr 1
  convert Fintype.sum_equiv (cubeEquiv (n := n)).symm
    (fun y => (((boolU f y : ℤˣ) : ℤ) : ℝ) * ∏ i ∈ S, (((y i : ℤˣ) : ℤ) : ℝ))
    (fun x => f x * ∏ i ∈ S, sign (x i)) (fun y => ?_)
  rw [toReal_boolU hf]
  congr 1
  rw [← Equiv.apply_symm_apply cubeEquiv y]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.symm_apply_apply]
  exact sign_toU _

theorem coeff_B {f : Cube (Fin n) → ℝ} (hf : IsBoolean f) (S : Finset (Fin n)) :
    ReaderB.SqrtDeg.fourier (ReaderB.SqrtDeg.toReal (boolU f)) S = OAI.SquareRootDegree.fourierCoeff f S := by
  rw [← coeff_A hf S]
  unfold ReaderB.SqrtDeg.fourier ReaderA.fourier ReaderB.SqrtDeg.toReal ReaderA.toReal ReaderB.SqrtDeg.sgn
    ReaderA.signReal
  congr 1
  simp

theorem deg_A {f : Cube (Fin n) → ℝ} (hf : IsBoolean f) :
    ReaderA.degree (ReaderA.toReal (boolU f)) = fourierDegree f := by
  unfold ReaderA.degree fourierDegree
  simp only [coeff_A hf]

theorem deg_B {f : Cube (Fin n) → ℝ} (hf : IsBoolean f) :
    ReaderB.SqrtDeg.deg (ReaderB.SqrtDeg.toReal (boolU f)) = fourierDegree f := by
  unfold ReaderB.SqrtDeg.deg fourierDegree
  simp only [coeff_B hf]

theorem nonconst_U {f : Cube (Fin n) → ℝ} (hf : IsBoolean f) (hnc : Nonconstant f) :
    ∃ x y, boolU f x ≠ boolU f y := by
  obtain ⟨x, y, hxy⟩ := hnc
  refine ⟨cubeEquiv x, cubeEquiv y, fun h => hxy ?_⟩
  have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h
  simp only [toReal_boolU hf, Equiv.symm_apply_apply] at this
  exact this

/-! ## Reader C's cube (`true ↦ +1`) -/

def flip : Cube (Fin n) ≃ Cube (Fin n) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i => Bool.not_not _
  right_inv x := funext fun i => Bool.not_not _

theorem sgn_flip (b : Bool) : ReaderC.sgn (!b) = sign b := by cases b <;> simp [ReaderC.sgn, sign]

def boolC (f : Cube (Fin n) → ℝ) : Cube (Fin n) → ℝ := fun x => f (flip x)

theorem coeff_C (f : Cube (Fin n) → ℝ) (S : Finset (Fin n)) :
    ReaderC.fhat n (boolC f) S = OAI.SquareRootDegree.fourierCoeff f S := by
  unfold ReaderC.fhat ReaderC.chi boolC OAI.SquareRootDegree.fourierCoeff average character
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  convert Fintype.sum_equiv (flip (n := n)) (fun x => f (flip x) * ∏ i ∈ S, ReaderC.sgn (x i))
    (fun x => f x * ∏ i ∈ S, sign (x i)) (fun x => ?_)
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  show ReaderC.sgn (x i) = sign (!(x i))
  rw [← sgn_flip, Bool.not_not]

theorem deg_C (f : Cube (Fin n) → ℝ) : ReaderC.deg n (boolC f) = fourierDegree f := by
  unfold ReaderC.deg fourierDegree
  simp only [coeff_C]

/-! ## Closures -/

theorem closure_A (hF : type_of% @main) : type_of% @ReaderA.reading_theorem_1_1 := by
  intro C hC
  obtain ⟨n, hn, f, hb, hnc, hlt⟩ := hF.1 C hC
  refine ⟨n, hn, boolU f, nonconst_U hb hnc, ?_⟩
  simp only [coeff_A hb, deg_A hb]
  exact hlt

theorem closure_A_sup (hF : type_of% @main) : type_of% @ReaderA.reading_theorem_1_1_sup := by
  rintro ⟨M, hM⟩
  apply hF.2
  refine ⟨M, ?_⟩
  rintro r ⟨n, hn, f, hb, hd, rfl⟩
  apply hM
  refine ⟨n, hn, boolU f, by rw [deg_A hb]; exact hd, ?_⟩
  simp only [coeff_A hb, deg_A hb]
  rfl

theorem closure_B (hF : type_of% @main) : type_of% @ReaderB.SqrtDeg.readingSqrtDegSigned := by
  intro C hC
  obtain ⟨n, hn, f, hb, hnc, hlt⟩ := hF.1 C hC
  refine ⟨n, hn, boolU f, nonconst_U hb hnc, ?_⟩
  simp only [coeff_B hb, deg_B hb]
  exact hlt

theorem closure_B_notBdd (hF : type_of% @main) : type_of% @ReaderB.SqrtDeg.readingSqrtDegNotBddAbove := by
  rintro ⟨M, hM⟩
  apply hF.2
  refine ⟨M, ?_⟩
  rintro r ⟨n, hn, f, hb, hd, rfl⟩
  apply hM
  refine ⟨n, hn, boolU f, by rw [deg_B hb]; exact hd, ?_⟩
  simp only [coeff_B hb, deg_B hb]
  rfl

theorem closure_B_sup (hF : type_of% @main) : type_of% @ReaderB.SqrtDeg.readingSqrtDegSup := by
  intro M
  obtain ⟨r, ⟨n, hn, f, hb, hd, rfl⟩, hr⟩ := not_bddAbove_iff.mp hF.2 M
  refine ⟨n, hn, boolU f, by rw [deg_B hb]; exact hd, ?_⟩
  simp only [coeff_B hb, deg_B hb]
  exact hr

theorem closure_C (hF : type_of% @main) : type_of% @ReaderC.reading_sqrtdeg_main := by
  intro C hC
  obtain ⟨n, hn, f, hb, ⟨x, y, hxy⟩, hlt⟩ := hF.1 C hC
  refine ⟨n, boolC f, hn, fun z => (hb (flip z)).symm, ⟨flip.symm x, flip.symm y, ?_⟩, ?_⟩
  · simpa [boolC] using hxy
  · simp only [coeff_C, deg_C]; exact hlt

theorem closure_C_sup (hF : type_of% @main) : type_of% @ReaderC.reading_sqrtdeg_sup := by
  intro M
  obtain ⟨r, ⟨n, hn, f, hb, hd, rfl⟩, hr⟩ := not_bddAbove_iff.mp hF.2 M
  refine ⟨n, boolC f, hn, fun z => (hb (flip z)).symm, by rw [deg_C]; exact hd, ?_⟩
  simp only [coeff_C, deg_C]
  exact hr

end TargetO.SqrtDeg

#print axioms TargetO.SqrtDeg.closure_A
#print axioms TargetO.SqrtDeg.closure_A_sup
#print axioms TargetO.SqrtDeg.closure_B
#print axioms TargetO.SqrtDeg.closure_B_notBdd
#print axioms TargetO.SqrtDeg.closure_B_sup
#print axioms TargetO.SqrtDeg.closure_C
#print axioms TargetO.SqrtDeg.closure_C_sup
