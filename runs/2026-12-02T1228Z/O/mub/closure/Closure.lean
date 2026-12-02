import Readings.mub
import ComparatorChallenges.MUBSix

/-!
# Target O closure, family mub (scope document 266, frozen challenge MUBSix)

Frozen hypothesis: `OAI.MUB6.fourier_and_family_bound` (Fourier vanishing for every order-six
complex Hadamard matrix not equivalent to the Tao matrix, uniformly over coordinate permutations;
every attainable mutually unbiased family has at most five members).

Links proved here.
* Fourier vanishing (all three readers): the readers' cubic matrices equal the frozen `tao`
  (exponent tables agree case by case; the frozen exponent two is the readers' minus one since
  the cube of omega is one); unimodularity as norm one is the frozen squared norm one; the
  readers' `g` is the frozen `g` (one sixth written as a reciprocal or a quotient); reader A
  uses the frozen action `alpha ∘ π`, readers B and C use `alpha ∘ π⁻¹`, closed by applying the
  frozen statement at the inverse permutation. Direction of equivalence: readers B and C state
  `¬ HadamardEquiv H T` with the frozen orientation (T obtained from H), closed by reordering
  the scalar product; reader A states `¬ HadamardEquiv T H` (H obtained from T), closed by the
  symmetry of the frozen relation (inverse permutations and inverse phases).
* No seven bases and the bound five (all three readers): a coordinate family of orthonormal
  vectors in the readers' sense is turned into a frozen `OrthonormalBasis` (Mathlib's inner
  product on `EuclideanSpace` is the readers' conjugate-linear-in-the-first-slot sum; six
  orthonormal vectors span), so the readers' families are frozen-attainable and the frozen
  family bound applies; seven is then excluded since seven exceeds five.
* Reader C's side statements: the cubic matrix is a complex Hadamard matrix and alpha is
  balanced, both proved outright (no frozen hypothesis needed).
* GAP, made precise: three pairwise unbiased bases of the six-dimensional space exist (standard
  basis and two tensor products of the classical unbiased pairs in dimensions two and three),
  proved here; hence for every reader "N(6) is three" (and the maximum paper's theorem and
  abstract) is equivalent to "there are no four mutually unbiased bases", the computer-assisted
  claim of the maximum paper, which the frozen statement (bound five) does not provide.
-/

namespace TargetO.MUB
open OAI.MUB6 Complex

lemma normSq_eq_one_iff (z : ℂ) : Complex.normSq z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq]; constructor
  · intro h; nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
  · intro h; rw [h]; norm_num

lemma omega_cube : omega ^ 3 = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have : ((3:ℕ):ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma omega_ne_zero : omega ≠ 0 := Complex.exp_ne_zero _

lemma omega_zpow_neg_one : omega ^ (-1 : ℤ) = omega ^ (2:ℕ) := by
  rw [zpow_neg_one]; apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ']; exact omega_cube

lemma tExpA (i j : Fin 6) : ReaderA.tExp i j =
    if taoExponent i j = 2 then -1 else (taoExponent i j : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [ReaderA.tExp, taoExponent, Int.ModEq]

lemma tExpB (i j : Fin 6) : ReaderB.cubicExp i j =
    if taoExponent i j = 2 then -1 else (taoExponent i j : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [ReaderB.cubicExp, taoExponent, Int.ModEq]

lemma tExpC (i j : Fin 6) : ReaderC.cubicExponent i j =
    if taoExponent i j = 2 then -1 else (taoExponent i j : ℤ) := by
  fin_cases i <;> fin_cases j <;> simp [ReaderC.cubicExponent, taoExponent]


lemma zpow_eq (i j : Fin 6) (e : ℤ) (he : e = if taoExponent i j = 2 then -1 else (taoExponent i j : ℤ)) :
    omega ^ e = tao i j := by
  unfold tao; subst he
  have : taoExponent i j = 0 ∨ taoExponent i j = 1 ∨ taoExponent i j = 2 := by
    fin_cases i <;> fin_cases j <;> simp [taoExponent]
  rcases this with h | h | h <;> rw [h]
  · simp
  · simp
  · simpa using omega_zpow_neg_one

lemma T_A : ReaderA.T = tao := by
  funext i j; exact zpow_eq i j _ (tExpA i j)

lemma T_B : ReaderB.cubicT = tao := by
  funext i j; exact zpow_eq i j _ (tExpB i j)

lemma T_C : ReaderC.cubicMatrix = tao := by
  funext i j; exact zpow_eq i j _ (tExpC i j)

lemma hadamard_bridge (H : CMatrix) (h1 : ∀ i j, ‖H i j‖ = 1)
    (h2 : H.conjTranspose * H = (6 : ℂ) • (1 : CMatrix)) : IsHadamard H :=
  ⟨fun i j => (normSq_eq_one_iff _).2 (h1 i j), h2⟩

/-- The frozen equivalence (`K` obtained from `H`) is symmetric, read in reader A's
orientation: if `tao` is obtained from `H`, then `H` is obtained from `tao`. -/
lemma equiv_symm_A (H : CMatrix) (h : Equivalent H tao) : ReaderA.HadamardEquiv tao H := by
  obtain ⟨r, c, u, v, hu, hv, hK⟩ := h
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by have := hu i; rw [h0] at this; simp at this
  have hv0 : ∀ j, v j ≠ 0 := fun j h0 => by have := hv j; rw [h0] at this; simp at this
  refine ⟨r.symm, c.symm, fun i => (u (r.symm i))⁻¹, fun j => (v (c.symm j))⁻¹, ?_, ?_, ?_⟩
  · intro i; rw [norm_inv]; simp [(normSq_eq_one_iff _).1 (hu _)]
  · intro j; rw [norm_inv]; simp [(normSq_eq_one_iff _).1 (hv _)]
  · intro i j
    rw [hK]; simp only [Equiv.apply_symm_apply]
    field_simp [hu0, hv0]

/-! ## Fourier vanishing -/

theorem closure_A_fourier (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderA.readingMUB_fourier_vanishing := by
  intro H hH hT π
  have hE : ¬ Equivalent H tao := fun h => hT (T_A ▸ equiv_symm_A H h)
  have := hF.1 H (hadamard_bridge H hH.1 hH.2) hE π
  simpa [g, character, permuteCharge, ReaderA.g, ReaderA.permAlpha, ReaderA.alpha, alpha] using this

theorem closure_B_fourier (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderB.readingFourier_vanishing := by
  intro H hH hT π
  have hE : ¬ Equivalent H tao := by
    rintro ⟨r, c, u, v, hu, hv, hK⟩
    refine hT ⟨r, c, u, v, fun i => (normSq_eq_one_iff _).1 (hu i),
      fun j => (normSq_eq_one_iff _).1 (hv j), fun i j => ?_⟩
    rw [T_B, hK]; ring
  have := hF.1 H (hadamard_bridge H hH.1 hH.2) hE π.symm
  simpa [g, character, permuteCharge, ReaderB.g, ReaderB.permCoord, ReaderB.α, alpha] using this

theorem closure_C_fourier (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderC.reading_mub_fourier_vanishing := by
  intro H hH hT π
  have hE : ¬ Equivalent H tao := by
    rintro ⟨r, c, u, v, hu, hv, hK⟩
    refine hT ⟨r, c, u, v, fun i => (normSq_eq_one_iff _).1 (hu i),
      fun j => (normSq_eq_one_iff _).1 (hv j), fun i j => ?_⟩
    rw [T_C, hK]; ring
  have := hF.1 H (hadamard_bridge H hH.1 hH.2) hE π.symm
  simpa [g, character, permuteCharge, ReaderC.gH, ReaderC.permAction, ReaderC.alpha, alpha] using this


/-! ## Mutually unbiased bases: coordinate families give frozen orthonormal bases -/

lemma inner_toLp (x y : Fin 6 → ℂ) :
    inner ℂ (WithLp.toLp 2 x : Space) (WithLp.toLp 2 y) = ∑ k, (starRingEnd ℂ) (x k) * y k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- A coordinate family of `m` pairwise unbiased orthonormal bases of `ℂ⁶` is attainable in the
frozen model. -/
lemma attainable_of {m : ℕ} (b : Fin m → Fin 6 → Fin 6 → ℂ)
    (hon : ∀ r i j, ∑ k, (starRingEnd ℂ) (b r i k) * b r j k = if i = j then 1 else 0)
    (hmu : ∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (∑ k, (starRingEnd ℂ) (b r i k) * b s j k) = 1 / 6) : Attainable m := by
  have hO : ∀ r, Orthonormal ℂ (fun i => (WithLp.toLp 2 (b r i) : Space)) := fun r => by
    rw [orthonormal_iff_ite]; intro i j; rw [inner_toLp]; exact hon r i j
  have hcard : Fintype.card Coord = Module.finrank ℂ Space := by simp
  let B : Fin m → Basis := fun r =>
    OrthonormalBasis.mk (hO r) (by
      rw [← coe_basisOfOrthonormalOfCardEqFinrank (hO r) hcard, Module.Basis.span_eq])
  refine ⟨B, fun r s hrs i j => ?_⟩
  simp only [B, OrthonormalBasis.coe_mk, inner_toLp]
  exact hmu r s hrs i j

lemma normSq_eq_norm_sq' (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm

lemma A_attainable {m : ℕ} (h : ReaderA.HasMUBFamily 6 m) : Attainable m := by
  obtain ⟨b, hon, hmu⟩ := h
  refine attainable_of b (fun r i j => hon r i j) (fun r s hrs i j => ?_)
  have := hmu r s hrs i j
  simp only [ReaderA.ip, normSq_eq_norm_sq'] at this
  simpa using this

lemma B_attainable {m : ℕ} (h : ReaderB.HasMUB 6 m) : Attainable m := by
  obtain ⟨b, hon, hmu⟩ := h
  refine attainable_of b (fun r i j => hon r i j) (fun r s hrs i j => ?_)
  have := hmu r s hrs i j
  simpa [ReaderB.ip] using this

lemma C_attainable {m : ℕ} (h : ReaderC.MUBFamilyOfSize 6 m) : Attainable m := by
  obtain ⟨b, hon, hmu⟩ := h
  refine attainable_of b (fun r i j => hon r i j) (fun r s hrs i j => ?_)
  have := hmu r s hrs i j
  simp only [ReaderC.ipC, normSq_eq_norm_sq'] at this
  simpa using this

theorem closure_A_N6_le_five (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderA.readingMUB_N6_le_five :=
  fun m h => hF.2 m (A_attainable h)

theorem closure_A_no_complete (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderA.readingMUB_no_complete_family := by
  rintro ⟨b, hon, hmu⟩
  have := closure_A_N6_le_five hF 7 ⟨b, hon, fun r s hrs i j => by simpa using hmu r s hrs i j⟩
  omega

theorem closure_B_N6_le_five (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderB.readingFourier_N6_le_five :=
  fun m h => hF.2 m (B_attainable h)

theorem closure_B_no_complete (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderB.readingFourier_noCompleteFamily := by
  rintro ⟨b, hb⟩
  have := closure_B_N6_le_five hF 7 ⟨b, hb⟩
  omega

theorem closure_C_N6_le_five (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderC.reading_mub_N6_le_5 :=
  fun m h => hF.2 m (C_attainable h)

theorem closure_C_no_complete (hF : type_of% @fourier_and_family_bound) :
    type_of% @ReaderC.reading_mub_no_complete_family := by
  intro h
  have := closure_C_N6_le_five hF 7 h
  omega


/-! ## Reader C's two side statements, proved outright (no frozen hypothesis needed) -/

lemma omega_norm : ‖omega‖ = 1 := by
  unfold omega; rw [Complex.norm_exp]; simp

lemma conj_omega : (starRingEnd ℂ) omega = omega ^ 2 := by
  have h : omega * (starRingEnd ℂ) omega = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, omega_norm]; simp
  have h2 : omega * omega ^ 2 = 1 := by rw [← pow_succ']; exact omega_cube
  exact mul_left_cancel₀ omega_ne_zero (h.trans h2.symm)

lemma omega_ne_one : omega ≠ 1 := by
  unfold omega; intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h0 : (1 - 3 * (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by linear_combination 3 * hn
  have : (1 : ℂ) = 3 * n := by
    have := (mul_eq_zero.1 h0).resolve_right hpi
    linear_combination this
  have h3 : (1 : ℤ) = 3 * n := by exact_mod_cast this
  omega

lemma omega_sum : 1 + omega + omega ^ 2 = 0 := by
  have h : (omega - 1) * (1 + omega + omega ^ 2) = 0 := by linear_combination omega_cube
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h) omega_ne_one
  · exact h

lemma tao_entry_mul (k i j : Coord) :
    star (tao k i) * tao k j = omega ^ ((2 * taoExponent k i + taoExponent k j) % 3) := by
  unfold tao
  rw [Complex.star_def, map_pow, conj_omega, ← pow_mul, ← pow_add]
  conv_lhs => rw [← Nat.mod_add_div (2 * taoExponent k i + taoExponent k j) 3, pow_add, pow_mul,
    omega_cube, one_pow, mul_one]

lemma tao_isHadamard : IsHadamard tao := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [normSq_eq_one_iff]; unfold tao; rw [norm_pow, omega_norm, one_pow]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, tao_entry_mul]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, taoExponent] <;>
      first | linear_combination 2 * omega_sum | norm_num

theorem closure_C_cubic_is_hadamard : type_of% @ReaderC.reading_mub_cubic_is_hadamard := by
  rw [ReaderC.IsComplexHadamard6, T_C]
  exact ⟨fun i j => (normSq_eq_one_iff _).1 (tao_isHadamard.1 i j), tao_isHadamard.2⟩

theorem closure_C_alpha_balanced : type_of% @ReaderC.reading_mub_alpha_balanced := by
  unfold ReaderC.IsBalanced; decide


/-! ## Three mutually unbiased bases exist in `ℂ⁶` (the lower bound `N(6) ≥ 3`)

The standard basis, and the two tensor-product bases `X ⊗ F` and `Y ⊗ G` built from
the standard pairs of unbiased bases of `ℂ²` and `ℂ³`, each scaled by the inverse square
root of six. -/

open ComplexConjugate

noncomputable def X2 (a x : Fin 2) : ℂ := (-1) ^ (a.val * x.val)
noncomputable def Y2 (a x : Fin 2) : ℂ := X2 a x * Complex.I ^ x.val
noncomputable def F3 (k y : Fin 3) : ℂ := omega ^ (k.val * y.val)
noncomputable def G3 (k y : Fin 3) : ℂ := omega ^ (k.val * y.val + min y.val 1)

lemma ipX (a a' : Fin 2) : ∑ x, conj (X2 a x) * X2 a' x = if a = a' then 2 else 0 := by
  fin_cases a <;> fin_cases a' <;> simp [X2, Fin.sum_univ_succ]; norm_num
lemma ipY (a a' : Fin 2) : ∑ x, conj (Y2 a x) * Y2 a' x = if a = a' then 2 else 0 := by
  fin_cases a <;> fin_cases a' <;> simp [Y2, X2, Fin.sum_univ_succ] <;> norm_num
lemma ipXY (a a' : Fin 2) : Complex.normSq (∑ x, conj (X2 a x) * Y2 a' x) = 2 := by
  fin_cases a <;> fin_cases a' <;> simp [Y2, X2, Fin.sum_univ_succ, Complex.normSq_apply] <;> norm_num
lemma ipF (k k' : Fin 3) : ∑ y, conj (F3 k y) * F3 k' y = if k = k' then 3 else 0 := by
  have h := omega_sum
  fin_cases k <;> fin_cases k' <;> simp [F3, Fin.sum_univ_succ, conj_omega] <;> grind
lemma ipG (k k' : Fin 3) : ∑ y, conj (G3 k y) * G3 k' y = if k = k' then 3 else 0 := by
  have h := omega_sum
  fin_cases k <;> fin_cases k' <;> simp [G3, Fin.sum_univ_succ, conj_omega] <;> grind
lemma ipFG (k k' : Fin 3) : Complex.normSq (∑ y, conj (F3 k y) * G3 k' y) = 3 := by
  have h := omega_sum
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self]
  fin_cases k <;> fin_cases k' <;> simp [F3, G3, Fin.sum_univ_succ, conj_omega, map_ofNat] <;> grind

lemma normX (a x : Fin 2) : ‖X2 a x‖ = 1 := by simp [X2]
lemma normY (a x : Fin 2) : ‖Y2 a x‖ = 1 := by simp [Y2, X2]
lemma normF (k y : Fin 3) : ‖F3 k y‖ = 1 := by simp [F3, omega_norm]
lemma normG (k y : Fin 3) : ‖G3 k y‖ = 1 := by simp [G3, omega_norm]

/-- Coordinates of `ℂ⁶` as pairs. -/
def e6 : Fin 6 ≃ Fin 2 × Fin 3 := (finProdFinEquiv (m := 2) (n := 3)).symm

lemma ip_tensor (u u' : Fin 2 → ℂ) (v v' : Fin 3 → ℂ) :
    ∑ x : Fin 6, conj (u (e6 x).1 * v (e6 x).2) * (u' (e6 x).1 * v' (e6 x).2) =
      (∑ a, conj (u a) * u' a) * (∑ b, conj (v b) * v' b) := by
  have := Equiv.sum_comp e6 (fun p : Fin 2 × Fin 3 => conj (u p.1 * v p.2) * (u' p.1 * v' p.2))
  rw [this, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul]; ring

/-- The scale: the inverse square root of six. -/
noncomputable def c6 : ℂ := ((Real.sqrt 6)⁻¹ : ℝ)

lemma conj_c6 : conj c6 = c6 := Complex.conj_ofReal _
lemma c6_sq : c6 * c6 = 1 / 6 := by
  unfold c6; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
lemma normSq_c6 : Complex.normSq c6 = 1 / 6 := by
  unfold c6; rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

noncomputable def tensorBasis (u : Fin 2 → Fin 2 → ℂ) (v : Fin 3 → Fin 3 → ℂ) : Fin 6 → Fin 6 → ℂ :=
  fun i x => c6 * (u (e6 i).1 (e6 x).1 * v (e6 i).2 (e6 x).2)

noncomputable def stdBasis : Fin 6 → Fin 6 → ℂ := fun i x => if i = x then 1 else 0

noncomputable def threeMUB : Fin 3 → Fin 6 → Fin 6 → ℂ := ![stdBasis, tensorBasis X2 F3, tensorBasis Y2 G3]

lemma ip_tensorBasis (u u' : Fin 2 → Fin 2 → ℂ) (v v' : Fin 3 → Fin 3 → ℂ) (i j : Fin 6) :
    ∑ x, conj (tensorBasis u v i x) * tensorBasis u' v' j x =
      (1 / 6) * ((∑ a, conj (u (e6 i).1 a) * u' (e6 j).1 a) *
        (∑ b, conj (v (e6 i).2 b) * v' (e6 j).2 b)) := by
  unfold tensorBasis
  simp only [map_mul, conj_c6]
  rw [← ip_tensor, ← c6_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul]; ring

lemma ip_std_left (w : Fin 6 → ℂ) (i : Fin 6) : ∑ x, conj (stdBasis i x) * w x = w i := by
  simp [stdBasis]

lemma ip_std_right (w : Fin 6 → ℂ) (i : Fin 6) : ∑ x, conj (w x) * stdBasis i x = conj (w i) := by
  simp [stdBasis]

lemma e6_eq_iff (i j : Fin 6) : ((e6 i).1 = (e6 j).1 ∧ (e6 i).2 = (e6 j).2) ↔ i = j := by
  rw [← Prod.ext_iff]; exact e6.injective.eq_iff

lemma orth_tensor (u : Fin 2 → Fin 2 → ℂ) (v : Fin 3 → Fin 3 → ℂ)
    (hu : ∀ a a', ∑ x, conj (u a x) * u a' x = if a = a' then 2 else 0)
    (hv : ∀ k k', ∑ y, conj (v k y) * v k' y = if k = k' then 3 else 0) (i j : Fin 6) :
    ∑ x, conj (tensorBasis u v i x) * tensorBasis u v j x = if i = j then 1 else 0 := by
  rw [ip_tensorBasis, hu, hv]
  by_cases h1 : (e6 i).1 = (e6 j).1 <;> by_cases h2 : (e6 i).2 = (e6 j).2
  · have : i = j := (e6_eq_iff i j).1 ⟨h1, h2⟩
    simp only [this, ite_true]; norm_num
  · have : i ≠ j := fun h => h2 (h ▸ rfl)
    simp [h2, this]
  · have : i ≠ j := fun h => h1 (h ▸ rfl)
    simp [h1, this]
  · have : i ≠ j := fun h => h1 (h ▸ rfl)
    simp [h1, this]

lemma normSq_tensor_entry (u : Fin 2 → Fin 2 → ℂ) (v : Fin 3 → Fin 3 → ℂ)
    (hu : ∀ a x, ‖u a x‖ = 1) (hv : ∀ k y, ‖v k y‖ = 1) (i x : Fin 6) :
    Complex.normSq (tensorBasis u v i x) = 1 / 6 := by
  unfold tensorBasis
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_c6, (normSq_eq_one_iff _).2 (hu _ _),
    (normSq_eq_one_iff _).2 (hv _ _)]; ring

/-- Three pairwise mutually unbiased orthonormal bases of `ℂ⁶`, in coordinates. -/
theorem three_mub_exist :
    (∀ r i j, ∑ k, conj (threeMUB r i k) * threeMUB r j k = if i = j then 1 else 0) ∧
    ∀ r s, r ≠ s → ∀ i j, Complex.normSq (∑ k, conj (threeMUB r i k) * threeMUB s j k) = 1 / 6 := by
  refine ⟨fun r i j => ?_, fun r s hrs i j => ?_⟩
  · fin_cases r
    · simp [threeMUB, stdBasis]
    · exact orth_tensor X2 F3 ipX ipF i j
    · exact orth_tensor Y2 G3 ipY ipG i j
  · fin_cases r <;> fin_cases s <;> simp only [threeMUB] at hrs ⊢ <;> try exact absurd rfl hrs
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, ip_std_left]
      exact normSq_tensor_entry X2 F3 normX normF j i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.reduceFinMk, Matrix.cons_val, ip_std_left]
      exact normSq_tensor_entry Y2 G3 normY normG j i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        ip_std_right, Complex.normSq_conj]
      exact normSq_tensor_entry X2 F3 normX normF i j
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.reduceFinMk,
        Matrix.cons_val, ip_tensorBasis, Complex.normSq_mul, ipXY, ipFG]
      norm_num
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.reduceFinMk, Matrix.cons_val,
        ip_std_right, Complex.normSq_conj]
      exact normSq_tensor_entry Y2 G3 normY normG i j
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.reduceFinMk,
        Matrix.cons_val, ip_tensorBasis, Complex.normSq_mul]
      have h1 : ∀ a a', Complex.normSq (∑ x, conj (Y2 a x) * X2 a' x) = 2 := fun a a' => by
        rw [← ipXY a' a, ← Complex.normSq_conj, map_sum]; simp [mul_comm]
      have h2 : ∀ k k', Complex.normSq (∑ y, conj (G3 k y) * F3 k' y) = 3 := fun k k' => by
        rw [← ipFG k' k, ← Complex.normSq_conj, map_sum]; simp [mul_comm]
      rw [h1, h2]; norm_num


/-! ## The readers' lower bound and the exact gap: `N(6) = 3` is exactly "no four bases" -/

lemma A_three : ReaderA.HasMUBFamily 6 3 := by
  obtain ⟨h1, h2⟩ := three_mub_exist
  refine ⟨threeMUB, fun r i j => h1 r i j, fun r s hrs i j => ?_⟩
  simp only [ReaderA.ip, normSq_eq_norm_sq']
  simpa using h2 r s hrs i j

lemma B_three : ReaderB.HasMUB 6 3 := by
  obtain ⟨h1, h2⟩ := three_mub_exist
  exact ⟨threeMUB, fun r i j => h1 r i j, fun r s hrs i j => by simpa [ReaderB.ip] using h2 r s hrs i j⟩

lemma C_three : ReaderC.MUBFamilyOfSize 6 3 := by
  obtain ⟨h1, h2⟩ := three_mub_exist
  refine ⟨threeMUB, fun r i j => h1 r i j, fun r s hrs i j => ?_⟩
  simp only [ReaderC.ipC, normSq_eq_norm_sq']
  simpa using h2 r s hrs i j

lemma A_mono {m n : ℕ} (h : ReaderA.HasMUBFamily 6 m) (hnm : n ≤ m) : ReaderA.HasMUBFamily 6 n := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨fun r => b (Fin.castLE hnm r), fun r => h1 _,
    fun r s hrs => h2 _ _ (fun e => hrs (Fin.castLE_injective hnm e))⟩

lemma B_mono {m n : ℕ} (h : ReaderB.HasMUB 6 m) (hnm : n ≤ m) : ReaderB.HasMUB 6 n := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨fun r => b (Fin.castLE hnm r), fun r => h1 _,
    fun r s hrs => h2 _ _ (fun e => hrs (Fin.castLE_injective hnm e))⟩

lemma C_mono {m n : ℕ} (h : ReaderC.MUBFamilyOfSize 6 m) (hnm : n ≤ m) :
    ReaderC.MUBFamilyOfSize 6 n := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨fun r => b (Fin.castLE hnm r), fun r => h1 _,
    fun r s hrs => h2 _ _ (fun e => hrs (Fin.castLE_injective hnm e))⟩

/-- Reader A: `N(6) = 3` (and the abstract, and the whole theorem) is exactly "no four bases". -/
theorem gap_A_N6_eq_three_iff : ReaderA.NEq 6 3 ↔ ¬ ReaderA.HasMUBFamily 6 4 := by
  constructor
  · intro h h4; have := h.2 h4; omega
  · intro h; refine ⟨A_three, fun m hm => ?_⟩
    by_contra hlt; exact h (A_mono hm (by simp at hlt; omega))

theorem gap_A_maximum_iff : (¬ ReaderA.HasMUBFamily 6 4 ∧ ReaderA.NEq 6 3) ↔
    ¬ ReaderA.HasMUBFamily 6 4 := by
  rw [gap_A_N6_eq_three_iff]; exact and_self_iff

theorem gap_B_N6_eq_three_iff : ReaderB.IsNumberMUB 6 3 ↔ ¬ ReaderB.HasMUB 6 4 := by
  constructor
  · intro h h4; have := h.2 4 h4; omega
  · intro h; refine ⟨B_three, fun m hm => ?_⟩
    by_contra hlt; exact h (B_mono hm (by omega))

theorem gap_B_maximum_iff : (¬ ReaderB.HasMUB 6 4 ∧ ReaderB.IsNumberMUB 6 3) ↔
    ¬ ReaderB.HasMUB 6 4 := by
  rw [gap_B_N6_eq_three_iff]; exact and_self_iff

theorem gap_C_N6_eq_three_iff : ReaderC.IsMaxMUBCount 6 3 ↔ ¬ ReaderC.MUBFamilyOfSize 6 4 := by
  constructor
  · intro h h4; have := h.2 4 h4; omega
  · intro h; refine ⟨C_three, fun m hm => ?_⟩
    by_contra hlt; exact h (C_mono hm (by omega))

end TargetO.MUB

#print axioms TargetO.MUB.closure_A_fourier
#print axioms TargetO.MUB.closure_B_fourier
#print axioms TargetO.MUB.closure_C_fourier
#print axioms TargetO.MUB.closure_A_no_complete
#print axioms TargetO.MUB.closure_B_no_complete
#print axioms TargetO.MUB.closure_C_no_complete
#print axioms TargetO.MUB.closure_A_N6_le_five
#print axioms TargetO.MUB.closure_B_N6_le_five
#print axioms TargetO.MUB.closure_C_N6_le_five
#print axioms TargetO.MUB.closure_C_cubic_is_hadamard
#print axioms TargetO.MUB.closure_C_alpha_balanced
#print axioms TargetO.MUB.three_mub_exist
#print axioms TargetO.MUB.gap_A_N6_eq_three_iff
#print axioms TargetO.MUB.gap_A_maximum_iff
#print axioms TargetO.MUB.gap_B_N6_eq_three_iff
#print axioms TargetO.MUB.gap_B_maximum_iff
#print axioms TargetO.MUB.gap_C_N6_eq_three_iff
