import Mathlib
import Readings.CurveC
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Reader C's claim 5 is false as read (run 2026-12-16T1827Z, row O175)

Reader C (`runs/2026-12-16T1227Z/O/curveperiods/C/reading.lean`, `reading_subspace_projective`) takes the selected
finite places as a `Finset (SelectedFinitePlace K)`; a selection is a place `v` together with an embedding
`ι : K →+* ℚ̄_p` inducing it, so one place can be selected twice through two different embeddings, with a system
of forms each time. The subspace theorem (and OpenAI's frozen `projective_subspace`) takes one system per place.
Counted twice, the place makes the left side the square of its factor, and the statement fails:

`K` quadratic, `v` a ramified place (`NumberField.exists_not_isUnramifiedAt_int`: `e ≥ 2`, so `deg v ≥ 2`), two
different embeddings `ι₁ ≠ ι₂` inducing `v` (OpenAI's `PPlace.card_fiber`: there are `deg v` of them), all forms
the identity, `ε = 1/2`, `x_k = (1, p^k)`. Left side `p^{-2k} · (p^{-k·deg v})² ≤ p^{-6k}`, height `p^{2k}`, right
side `p^{-5k}`: every `x_k` (`k ≥ 1`) is a solution, and no two of them lie in one proper subspace of `K²`.
-/

namespace TargetO.CurveRefuteC5

open ReaderCurveC OAI.NumberTheory.Transcendence.Arith NumberField IsDedekindDomain

/-- The test points `(1, p^k)`. -/
def xk (K : Type) [Field K] (p k : ℕ) : Fin 2 → K := ![1, (p : K) ^ k]

@[simp] lemma xk_zero (K : Type) [Field K] (p k : ℕ) : xk K p k 0 = 1 := rfl
@[simp] lemma xk_one (K : Type) [Field K] (p k : ℕ) : xk K p k 1 = (p : K) ^ k := rfl

lemma xk_ne_zero (K : Type) [Field K] (p k : ℕ) : xk K p k ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

lemma sum_one_mul {R : Type*} [Semiring R] (f : Fin 2 → R) (i : Fin 2) :
    ∑ j, (1 : Matrix (Fin 2) (Fin 2) R) i j * f j = f i := by
  simp [Matrix.one_apply]

lemma iSup_fin2_right (f : Fin 2 → ℝ) (h : f 0 ≤ f 1) : (⨆ j, f j) = f 1 :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.mpr ⟨h, le_rfl⟩)) (le_ciSup (Finite.bddAbove_range f) 1)

lemma iSup_fin2_left (f : Fin 2 → ℝ) (h : f 1 ≤ f 0) : (⨆ j, f j) = f 0 :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.mpr ⟨le_rfl, h⟩)) (le_ciSup (Finite.bddAbove_range f) 0)

lemma toAdd_unzero_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) : (WithZero.unzero hx).toAdd = WithZero.log x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

/-- Reader C's `finAbs` is Mathlib's `adicAbv`. -/
lemma finAbs_eq_adicAbv (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (x : K) : finAbs K w x = NumberField.HeightOneSpectrum.adicAbv K w x := by
  unfold finAbs
  split_ifs with hx
  · simp [hx]
  · have hv : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ hv,
      NNReal.coe_zpow, NNReal.coe_natCast, toAdd_unzero_eq_log]

/-- The link of a selection: `finAbs v = ‖ι ·‖ ^ deg v` for an embedding inducing `v`. -/
lemma finAbs_eq_norm_pow (K : Type) [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (V : PPlace K p) (ι : K →+* PadicAlgCl p) (h : PPlace.ofHom p ι = V) (x : K) :
    finAbs K V.val x = ‖ι x‖ ^ V.val.deg := by
  rw [← PPlace.abv_ofHom p ι x, h, FinPlace.abv_pow_deg, FinPlace.mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding, finAbs_eq_adicAbv]

/-- Reader C's `localDeg` of an embedding inducing `V` is `deg V`. -/
lemma localDeg_eq (K : Type) [Field K] [NumberField K] (P : {p : ℕ // p.Prime})
    (V : PPlace K P.1) (ι : K →+* PadicAlgCl P.1) (h : PPlace.ofHom P.1 ι = V) :
    localDeg K P ι = V.val.deg := by
  have hset : {τ : K →+* PadicAlgCl P.1 | ∀ x : K, padicAbs P (τ x) = padicAbs P (ι x)} =
      {τ | PPlace.ofHom P.1 τ = V} := by
    ext τ
    have hx : ∀ x, ‖ι x‖ = V.val.abv x := (PPlace.ofHom_eq_iff ι V).mp h
    simp only [Set.mem_setOf_eq, padicAbs]
    rw [PPlace.ofHom_eq_iff τ V]
    simp only [hx]
  unfold localDeg
  rw [hset, ← Nat.card_coe_set_eq]
  exact PPlace.card_fiber V (PadicAlgCl P.1)

/-- A quadratic field has a finite place of degree at least two (a ramified one). -/
lemma exists_deg_ge_two (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K ≠ 1) :
    ∃ v : FinPlace K, 2 ≤ v.deg := by
  obtain ⟨P, hP, hram⟩ := NumberField.exists_not_isUnramifiedAt_int (K := K) (𝒪 := 𝓞 K) hK
  have hbot : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)
  let v : FinPlace K := ⟨P, hP.isPrime, hbot⟩
  refine ⟨v, ?_⟩
  have he : v.e ≠ 1 := by
    intro h1
    apply hram
    rw [Algebra.isUnramifiedAt_iff_of_isDedekindDomain]
    exact h1
  have h1 := v.e_pos
  have h2 := v.f_pos
  unfold FinPlace.deg
  have h3 : 2 ≤ v.e := by omega
  nlinarith

/-- Two different embeddings inducing a place of degree at least two. -/
lemma exists_two_embeddings (K : Type) [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (V : PPlace K p) (hd : 2 ≤ V.val.deg) :
    ∃ ι₁ ι₂ : K →+* PadicAlgCl p, PPlace.ofHom p ι₁ = V ∧ PPlace.ofHom p ι₂ = V ∧ ι₁ ≠ ι₂ := by
  have hc := PPlace.card_fiber V (PadicAlgCl p)
  have h1 : 1 < Nat.card {σ : K →+* PadicAlgCl p // PPlace.ofHom p σ = V} := by omega
  have : Finite {σ : K →+* PadicAlgCl p // PPlace.ofHom p σ = V} :=
    Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, b, hab⟩ := (Finite.one_lt_card_iff_nontrivial.mp h1).exists_pair_ne
  exact ⟨a.1, b.1, a.2, b.2, fun h => hab (Subtype.ext h)⟩

lemma norm_natCast_padic (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]

/-- Every finite place: the sup of `finAbs` over `(1, p^k)` is `1`. -/
lemma fin_sup (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (p k : ℕ) :
    (⨆ j, finAbs K v (xk K p k j)) = 1 := by
  rw [iSup_fin2_left (fun j => finAbs K v (xk K p k j))]
  · simp [finAbs_eq_adicAbv]
  · simp only [xk_zero, xk_one, finAbs_eq_adicAbv, map_one, map_pow]
    exact pow_le_one₀ (by positivity) (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K v p)

lemma inf_norm_one (K : Type) [Field K] [NumberField K] (w : InfinitePlace K) (p k : ℕ) :
    ‖w.embedding (xk K p k 1)‖ = (p : ℝ) ^ k := by
  simp

lemma inf_sup (K : Type) [Field K] [NumberField K] (w : InfinitePlace K) (p k : ℕ) (hp : 0 < p) :
    (⨆ j, ‖w.embedding (xk K p k j)‖ ^ w.mult) = ((p : ℝ) ^ k) ^ w.mult := by
  rw [iSup_fin2_right (fun j => ‖w.embedding (xk K p k j)‖ ^ w.mult)]
  · simp
  · simp only [xk_zero, xk_one, map_one, norm_one, one_pow, map_pow, map_natCast, norm_pow,
      Complex.norm_natCast]
    exact one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hp))

lemma inf_factor (K : Type) [Field K] [NumberField K] (w : InfinitePlace K) (p k : ℕ)
    (hp : 0 < p) :
    ∏ i : Fin 2, (‖∑ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * w.embedding (xk K p k j)‖ ^ w.mult) /
        (⨆ j, ‖w.embedding (xk K p k j)‖ ^ w.mult) = (((p : ℝ) ^ k) ^ w.mult)⁻¹ := by
  rw [inf_sup K w p k hp]
  simp only [sum_one_mul, Fin.prod_univ_two, xk_zero, xk_one, map_one, norm_one, one_pow, map_pow,
    map_natCast, norm_pow, Complex.norm_natCast]
  have : ((p : ℝ) ^ k) ^ w.mult ≠ 0 := by positivity
  field_simp

lemma inf_prod (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (p k : ℕ)
    (hp : 0 < p) :
    ∏ w : InfinitePlace K, ∏ i : Fin 2,
        (‖∑ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * w.embedding (xk K p k j)‖ ^ w.mult) /
        (⨆ j, ‖w.embedding (xk K p k j)‖ ^ w.mult) = (((p : ℝ) ^ k) ^ 2)⁻¹ := by
  simp_rw [inf_factor K _ p k hp]
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hK]

lemma height_xk (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (p k : ℕ)
    (hp : 0 < p) : heightRel K (xk K p k) = ((p : ℝ) ^ k) ^ 2 := by
  unfold heightRel
  simp_rw [fin_sup K _ p k, finprod_one, mul_one, inf_sup K _ p k hp]
  rw [finprod_eq_prod_of_fintype, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hK]

lemma fin_factor (K : Type) [Field K] [NumberField K] (P : {p : ℕ // p.Prime})
    (V : PPlace K P.1) (ι : K →+* PadicAlgCl P.1) (hι : PPlace.ofHom P.1 ι = V)
    (hd : 2 ≤ V.val.deg) (k : ℕ) :
    ∏ i : Fin 2, (padicAbs P (∑ j, (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl P.1)) i j *
        ι (xk K P.1 k j)) ^ localDeg K P ι) / (⨆ j, finAbs K V.val (xk K P.1 k j))
      ≤ (((P.1 : ℝ) ^ k) ^ 2)⁻¹ := by
  rw [localDeg_eq K P V ι hι, fin_sup]
  simp only [sum_one_mul, Fin.prod_univ_two, xk_zero, xk_one, map_one, padicAbs, norm_one,
    one_pow, map_pow, map_natCast, norm_pow, norm_natCast_padic, div_one, one_mul]
  have hq : (1 : ℝ) ≤ P.1 := by exact_mod_cast P.2.one_lt.le
  calc (((P.1 : ℝ)⁻¹) ^ k) ^ V.val.deg ≤ (((P.1 : ℝ)⁻¹) ^ k) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq)) hd
    _ = (((P.1 : ℝ) ^ k) ^ 2)⁻¹ := by rw [inv_pow, inv_pow]

lemma key_ineq (a : ℝ) (ha : 1 < a) : a⁻¹ * (a⁻¹ * a⁻¹) < a ^ (-((2 : ℕ) : ℝ) - 1 / 2) := by
  have h3 : a⁻¹ * (a⁻¹ * a⁻¹) = a ^ (-3 : ℝ) := by
    rw [Real.rpow_neg (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [h3]
  exact Real.rpow_lt_rpow_of_exponent_lt ha (by norm_num)

/-- A subspace of `K²` containing `(1, a)` and `(1, b)` with `a ≠ b` is everything. -/
lemma eq_top_of_mem (K : Type) [Field K] (W : Submodule K (Fin 2 → K)) (a b : K) (hab : a ≠ b)
    (ha : ![1, a] ∈ W) (hb : ![1, b] ∈ W) : W = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hy : y = (y 0 - (y 1 - a * y 0) / (b - a)) • ![1, a] + ((y 1 - a * y 0) / (b - a)) • ![1, b] := by
    funext i
    fin_cases i
    · simp
    · simp
      field_simp
      ring
  rw [hy]
  exact W.add_mem (W.smul_mem _ ha) (W.smul_mem _ hb)

lemma fin_factor_nonneg (K : Type) [Field K] [NumberField K] (P : {p : ℕ // p.Prime})
    (v : HeightOneSpectrum (𝓞 K)) (ι : K →+* PadicAlgCl P.1) (k : ℕ) :
    0 ≤ ∏ i : Fin 2, (padicAbs P (∑ j, (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl P.1)) i j *
        ι (xk K P.1 k j)) ^ localDeg K P ι) / (⨆ j, finAbs K v (xk K P.1 k j)) := by
  simp only [padicAbs, fin_sup, div_one]
  positivity

/-- The refutation, for any quadratic field. -/
theorem refute_of_quadratic (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) :
    ¬ (type_of% @ReaderCurveC.reading_subspace_projective) := by
  intro H
  classical
  obtain ⟨v, hv⟩ := exists_deg_ge_two K (by omega)
  let P : {p : ℕ // p.Prime} := ⟨v.resPrime.1, v.resPrime.2⟩
  let V : PPlace K P.1 := ⟨v, rfl⟩
  obtain ⟨ι₁, ι₂, h₁, h₂, hne⟩ := exists_two_embeddings K V hv
  have link (ι : K →+* PadicAlgCl P.1) (h : PPlace.ofHom P.1 ι = V) (x : K) :
      finAbs K v x = padicAbs P (ι x) ^ localDeg K P ι := by
    rw [localDeg_eq K P V ι h]
    exact finAbs_eq_norm_pow K V ι h x
  let s₁ : SelectedFinitePlace K := ⟨v, P, ι₁, link ι₁ h₁⟩
  let s₂ : SelectedFinitePlace K := ⟨v, P, ι₂, link ι₂ h₂⟩
  have hs : s₁ ≠ s₂ := by
    intro h
    simp only [s₁, s₂, SelectedFinitePlace.mk.injEq, heq_eq_eq, true_and] at h
    exact hne h
  have hP : 0 < P.1 := P.2.pos
  obtain ⟨U, hUtop, hU⟩ := H K 2 le_rfl (fun _ => 1)
    (fun w => ⟨fun i j => by
      simp only [Matrix.one_apply]
      split_ifs
      exacts [fieldF.one_mem, fieldF.zero_mem], by simp⟩)
    {s₁, s₂} (fun s => 1)
    (fun s _ => ⟨by simp, fun i j => by
      simp only [Matrix.one_apply]
      split_ifs
      exacts [isAlgebraic_one, isAlgebraic_zero]⟩)
    (1 / 2) (by norm_num)
  have hsol : ∀ k : ℕ, ∃ W ∈ U, xk K P.1 (k + 1) ∈ W := by
    intro k
    apply hU _ (xk_ne_zero K P.1 (k + 1))
    rw [Finset.prod_pair hs, inf_prod K hK P.1 (k + 1) hP, height_xk K hK P.1 (k + 1) hP]
    have hq : (1 : ℝ) < P.1 := by exact_mod_cast P.2.one_lt
    have ha : 1 < ((P.1 : ℝ) ^ (k + 1)) ^ 2 :=
      one_lt_pow₀ (one_lt_pow₀ hq (by omega)) (by norm_num)
    refine lt_of_le_of_lt ?_ (key_ineq _ ha)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (fin_factor K P V ι₁ h₁ hv (k + 1)) (fin_factor K P V ι₂ h₂ hv (k + 1))
        (fin_factor_nonneg K P v ι₂ (k + 1)) (by positivity))
      (by positivity)
  choose g hgU hgx using hsol
  obtain ⟨k, l, hkl, hgkl⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (⟨g k, hgU k⟩ : U))
  have hg : g k = g l := congrArg Subtype.val hgkl
  apply hUtop (g k) (hgU k)
  have hp2 : 2 ≤ P.1 := P.2.two_le
  refine eq_top_of_mem K (g k) ((P.1 : K) ^ (k + 1)) ((P.1 : K) ^ (l + 1)) ?_ (hgx k) (hg ▸ hgx l)
  rw [← Nat.cast_pow, ← Nat.cast_pow, Ne, Nat.cast_inj]
  intro h
  exact hkl (by have := Nat.pow_right_injective hp2 h; omega)

/-- `ℚ(ζ₃)` is quadratic. -/
lemma finrank_cyclotomic_three : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have h := IsCyclotomicExtension.finrank (n := 3) (K := ℚ) (CyclotomicField 3 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by norm_num))
  rw [Nat.totient_prime Nat.prime_three] at h
  exact h

theorem reading_C5_false : ¬ (type_of% @ReaderCurveC.reading_subspace_projective) :=
  refute_of_quadratic (CyclotomicField 3 ℚ) finrank_cyclotomic_three

end TargetO.CurveRefuteC5

#print axioms TargetO.CurveRefuteC5.reading_C5_false
