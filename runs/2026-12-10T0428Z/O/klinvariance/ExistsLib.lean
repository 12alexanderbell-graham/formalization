import Readings.klinvariance
import OAI.RepresentationTheory.KazhdanLusztig.Invariance
import OAI.RepresentationTheory.KazhdanLusztig.CanonicalKL

/-!
# O129 (`KLInvariance`): existence and uniqueness of the KL family, readers A and B (run 2026-12-10T0428Z)

Closed outright: `ReaderA.reading_KL_exists_unique` and `ReaderB.readingKLFamily_existsUnique`.

* Existence: OpenAI's library constructs a normalized family,
  `OAI.KLInvariance.constructed_normalizedKL` (`CanonicalKL.lean`); the reverse bridges
  `A_of_normalized`, `B_of_normalized` (new here) turn `NormalizedKL` into the readers' `IsKLFamily`
  (reader A: Laurent reciprocity over the finite interval `interval_finite`, degree bound
  coefficientwise, the R-recursion split into `R_rec_down`/`R_rec_up`; reader B: its identities are
  the frozen ones, its reciprocity sums over any finset enumerating the interval).
* Uniqueness: forward bridges `A_normalized`, `B_normalized` (copied from `Closure.KLInvariance`,
  which imports the challenge) and the library's `normalizedKL_unique`; reader B's bridge uses the
  library's `interval_finite`.
-/

namespace KLClosure

open Polynomial OAI.KLInvariance

universe u v

section Lib

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

/-! ### Copied from `Closure.KLInvariance` (run 2026-12-03T0228Z) -/

theorem step_iff (cs : CoxeterSystem M W) (x y : W) :
    (∃ t, cs.IsReflection t ∧ y = t * x ∧ cs.length x < cs.length y) ↔ BruhatStep cs x y := by
  constructor
  · rintro ⟨t, ht, rfl, hl⟩; exact ⟨hl, t, ht, rfl⟩
  · rintro ⟨hl, t, ht, rfl⟩; exact ⟨t, ht, rfl, hl⟩

theorem rtg_iff_of_step (cs : CoxeterSystem M W) {r : W → W → Prop}
    (hr : ∀ x y, r x y ↔ BruhatStep cs x y) (x y : W) :
    Relation.ReflTransGen r x y ↔ BruhatLE cs x y := by
  have : r = BruhatStep cs := funext fun x => funext fun y => propext (hr x y)
  subst this
  exact Iff.rfl

theorem transGen_iff_of_step (cs : CoxeterSystem M W) {r : W → W → Prop}
    (hr : ∀ x y, r x y ↔ BruhatStep cs x y) (x y : W) :
    Relation.TransGen r x y ↔ BruhatLE cs x y ∧ x ≠ y := by
  have : r = BruhatStep cs := funext fun x => funext fun y => propext (hr x y)
  subst this
  constructor
  · intro h
    refine ⟨h.to_reflTransGen, ?_⟩
    rintro rfl
    have key : ∀ {p q : W}, Relation.TransGen (BruhatStep cs) p q → cs.length p < cs.length q := by
      intro p q hpq
      induction hpq with
      | single st => exact st.1
      | tail _ st ih => exact ih.trans st.1
    exact lt_irrefl _ (key h)
  · rintro ⟨h, hne⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with e | h'
    · exact absurd e.symm hne
    · exact h'

theorem not_lt_simple_mul (cs : CoxeterSystem M W) (x : W) (i : B)
    (h : ¬ cs.length (cs.simple i * x) < cs.length x) :
    cs.length x < cs.length (cs.simple i * x) := by
  rcases cs.length_simple_mul x i with e | e <;> omega

theorem finsum_interval_eq (cs : CoxeterSystem M W) (x y : W) (f : W → ℤ[X]) :
    ∑ᶠ z : Interval cs x y, f z.val = ∑ᶠ z ∈ {z : W | BruhatLE cs x z ∧ BruhatLE cs z y}, f z :=
  finsum_set_coe_eq_finsum_mem (f := f) {z : W | BruhatLE cs x z ∧ BruhatLE cs z y}

theorem natDegree_bound {p : ℤ[X]} {m n : ℕ} (hmn : m < n)
    (h : ∀ k, p.coeff k ≠ 0 → 2 * k + m < n) : 2 * p.natDegree < n - m := by
  by_cases hp : p = 0
  · subst hp; rw [natDegree_zero]; omega
  · have := h p.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hp); omega

theorem toLaurent_reflect_monomial (d i : ℕ) (hi : i ≤ d) (c : ℤ) :
    toLaurent (reflect d (monomial i c)) =
      LaurentPolynomial.T (d : ℤ) * LaurentPolynomial.invert (toLaurent (monomial i c)) := by
  rw [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow, revAt_le hi, toLaurent_C_mul_X_pow,
    toLaurent_C_mul_X_pow, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
    mul_left_comm, ← LaurentPolynomial.T_add]
  congr 2
  omega

theorem toLaurent_reflect_of_natDegree_le (d : ℕ) (p : ℤ[X]) (hp : p.natDegree ≤ d) :
    toLaurent (reflect d p) =
      LaurentPolynomial.T (d : ℤ) * LaurentPolynomial.invert (toLaurent p) := by
  have key : ∀ (c : ℕ → ℤ) (s : Finset ℕ), (∀ i ∈ s, i ≤ d) →
      toLaurent (reflect d (∑ i ∈ s, monomial i (c i))) =
        LaurentPolynomial.T (d : ℤ) *
          LaurentPolynomial.invert (toLaurent (∑ i ∈ s, monomial i (c i))) := by
    intro c s
    classical
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp only [Finset.sum_empty, reflect_zero, map_zero, mul_zero]
    · intro j s hj ih hs
      rw [Finset.sum_insert hj, reflect_add, map_add, map_add, map_add, mul_add,
        toLaurent_reflect_monomial d j (hs j (Finset.mem_insert_self j s)) (c j),
        ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
  rw [p.as_sum_range' (d + 1) (by omega)]
  exact key (fun i => p.coeff i) _ (fun i hi => by rw [Finset.mem_range] at hi; omega)

theorem A_le_iff (cs : CoxeterSystem M W) (x y : W) : ReaderA.bruhatLE cs x y ↔ BruhatLE cs x y :=
  rtg_iff_of_step cs (fun a c => step_iff cs a c) x y

theorem A_lt_iff (cs : CoxeterSystem M W) (x y : W) :
    ReaderA.bruhatLT cs x y ↔ BruhatLE cs x y ∧ x ≠ y :=
  transGen_iff_of_step cs (fun a c => step_iff cs a c) x y

theorem A_simple_lt (cs : CoxeterSystem M W) (i : B) (x : W)
    (h : cs.length (cs.simple i * x) < cs.length x) : ReaderA.bruhatLT cs (cs.simple i * x) x :=
  Relation.TransGen.single
    ⟨cs.simple i, cs.isReflection_simple i, (cs.simple_mul_simple_cancel_left i).symm, h⟩

theorem A_normalized (cs : CoxeterSystem M W) {R P : W → W → ℤ[X]}
    (hKL : ReaderA.IsKLFamily cs R P) : NormalizedKL cs (R, P) where
  R_diagonal := hKL.R_self
  R_zero x y hn := hKL.R_zero x y (fun h => hn ((A_le_iff cs x y).mp h))
  R_recursion x y i hy := by
    have hyLT := A_simple_lt cs i y hy
    show R x y = _
    split_ifs with hx
    · exact hKL.R_rec_down x y i hyLT (A_simple_lt cs i x hx)
    · exact hKL.R_rec_up x y i hyLT (Relation.TransGen.single
        ⟨cs.simple i, cs.isReflection_simple i, rfl, not_lt_simple_mul cs x i hx⟩)
  P_diagonal := hKL.P_self
  P_zero x y hn := hKL.P_zero x y (fun h => hn ((A_le_iff cs x y).mp h))
  P_degree x y hle hne :=
    natDegree_bound (length_lt_of_bruhat_ne cs hle hne)
      (hKL.P_deg x y ((A_lt_iff cs x y).mpr ⟨hle, hne⟩))
  reciprocity x y hle := by
    obtain ⟨F, hF, heq⟩ := hKL.reciprocity x y ((A_le_iff cs x y).mpr hle)
    have hl := length_le_of_bruhat cs hle
    have hd : ((cs.length y : ℤ) - (cs.length x : ℤ)) = ((cs.length y - cs.length x : ℕ) : ℤ) := by
      omega
    rw [hd] at heq
    have hdegle : (P x y).natDegree ≤ cs.length y - cs.length x := by
      by_cases hxe : x = y
      · subst hxe; rw [hKL.P_self]; simp
      · have := natDegree_bound (length_lt_of_bruhat_ne cs hle hxe)
          (hKL.P_deg x y ((A_lt_iff cs x y).mpr ⟨hle, hxe⟩))
        omega
    rw [← toLaurent_reflect_of_natDegree_le _ _ hdegle] at heq
    have heq' := Polynomial.toLaurent_injective heq
    show reflect (cs.length y - cs.length x) (P x y) =
      ∑ᶠ z : Interval cs x y, R x z.val * P z.val y
    rw [heq', finsum_interval_eq cs x y (fun z => R x z * P z y)]
    have hset : {z : W | BruhatLE cs x z ∧ BruhatLE cs z y} = (F : Set W) := by
      ext z
      simp only [Finset.mem_coe, hF, A_le_iff]; exact Iff.rfl
    rw [hset, finsum_mem_coe_finset]

theorem B_le_iff (cs : CoxeterSystem M W) (x y : W) : ReaderB.bruhatLE cs x y ↔ BruhatLE cs x y :=
  rtg_iff_of_step cs (fun a c => step_iff cs a c) x y

theorem B_normalized (cs : CoxeterSystem M W)
    (hfin : ∀ x y : W, Set.Finite {z : W | BruhatLE cs x z ∧ BruhatLE cs z y})
    {P R : W → W → ℤ[X]} (hKL : ReaderB.IsKLFamily cs P R) : NormalizedKL cs (R, P) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hKL
  exact {
    R_diagonal := fun x => (h1 x).2
    R_zero := fun x y hn => (h2 x y (fun h => hn ((B_le_iff cs x y).mp h))).2
    R_recursion := fun x y i hy => h4 i x y hy
    P_diagonal := fun x => (h1 x).1
    P_zero := fun x y hn => (h2 x y (fun h => hn ((B_le_iff cs x y).mp h))).1
    P_degree := fun x y hle hne => natDegree_bound (length_lt_of_bruhat_ne cs hle hne)
      (h3 x y ((B_le_iff cs x y).mpr hle) hne)
    reciprocity := fun x y hle => by
      have h := h5 x y ((B_le_iff cs x y).mpr hle) (hfin x y).toFinset
        (fun z => by rw [Set.Finite.mem_toFinset, B_le_iff, B_le_iff]; exact Iff.rfl)
      show reflect (cs.length y - cs.length x) (P x y) =
        ∑ᶠ z : Interval cs x y, R x z.val * P z.val y
      rw [h, finsum_interval_eq cs x y (fun z => R x z * P z y), ← finsum_mem_coe_finset,
        Set.Finite.coe_toFinset] }

/-! ### New: the reverse bridges and interval finiteness from the library -/

theorem interval_set_finite (cs : CoxeterSystem M W) (x y : W) :
    Set.Finite {z : W | BruhatLE cs x z ∧ BruhatLE cs z y} :=
  Set.finite_coe_iff.mp (interval_finite cs x y)

/-- Coefficientwise degree bound from the frozen `natDegree` bound. -/
theorem coeff_bound {p : ℤ[X]} {m n : ℕ} (hmn : m < n) (h : 2 * p.natDegree < n - m) :
    ∀ k, p.coeff k ≠ 0 → 2 * k + m < n := by
  intro k hk
  have := Polynomial.le_natDegree_of_ne_zero hk
  omega

/-- Frozen reciprocity as a finset sum over any finset enumerating the interval. -/
theorem reciprocity_finset (cs : CoxeterSystem M W) {R P : W → W → ℤ[X]}
    (h : NormalizedKL cs (R, P)) (x y : W) (hle : BruhatLE cs x y) (S : Finset W)
    (hS : ∀ z, z ∈ S ↔ BruhatLE cs x z ∧ BruhatLE cs z y) :
    reflect (cs.length y - cs.length x) (P x y) = ∑ z ∈ S, R x z * P z y := by
  have h0 := h.reciprocity x y hle
  change reflect (cs.length y - cs.length x) (P x y) =
    ∑ᶠ z : Interval cs x y, R x z.val * P z.val y at h0
  rw [h0, finsum_interval_eq cs x y (fun z => R x z * P z y)]
  have hset : {z : W | BruhatLE cs x z ∧ BruhatLE cs z y} = (S : Set W) := by
    ext z; simp only [Finset.mem_coe, hS]; exact Iff.rfl
  rw [hset, finsum_mem_coe_finset]

/-- The frozen `NormalizedKL` implies reader A's `IsKLFamily`. -/
theorem A_of_normalized (cs : CoxeterSystem M W) {R P : W → W → ℤ[X]}
    (h : NormalizedKL cs (R, P)) : ReaderA.IsKLFamily cs R P where
  R_self := h.R_diagonal
  P_self := h.P_diagonal
  R_zero x y hn := h.R_zero x y (fun h' => hn ((A_le_iff cs x y).mpr h'))
  P_zero x y hn := h.P_zero x y (fun h' => hn ((A_le_iff cs x y).mpr h'))
  P_deg x y hlt := by
    obtain ⟨hle, hne⟩ := (A_lt_iff cs x y).mp hlt
    exact coeff_bound (length_lt_of_bruhat_ne cs hle hne) (h.P_degree x y hle hne)
  R_rec_down x y i hy hx := by
    obtain ⟨hyle, hyne⟩ := (A_lt_iff cs _ _).mp hy
    obtain ⟨hxle, hxne⟩ := (A_lt_iff cs _ _).mp hx
    have hr := h.R_recursion x y i (length_lt_of_bruhat_ne cs hyle hyne)
    rw [if_pos (length_lt_of_bruhat_ne cs hxle hxne)] at hr
    exact hr
  R_rec_up x y i hy hx := by
    obtain ⟨hyle, hyne⟩ := (A_lt_iff cs _ _).mp hy
    obtain ⟨hxle, hxne⟩ := (A_lt_iff cs _ _).mp hx
    have hr := h.R_recursion x y i (length_lt_of_bruhat_ne cs hyle hyne)
    rw [if_neg (not_lt.mpr (length_lt_of_bruhat_ne cs hxle hxne).le)] at hr
    exact hr
  reciprocity x y hle' := by
    have hle := (A_le_iff cs x y).mp hle'
    refine ⟨(interval_set_finite cs x y).toFinset, fun z => ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset, A_le_iff, A_le_iff]; exact Iff.rfl
    · have hl := length_le_of_bruhat cs hle
      have hd : ((cs.length y : ℤ) - (cs.length x : ℤ)) =
          ((cs.length y - cs.length x : ℕ) : ℤ) := by omega
      have hdegle : (P x y).natDegree ≤ cs.length y - cs.length x := by
        by_cases hxe : x = y
        · subst hxe; rw [show P x x = 1 from h.P_diagonal x]; simp
        · have : 2 * (P x y).natDegree < cs.length y - cs.length x := h.P_degree x y hle hxe
          omega
      rw [hd, ← toLaurent_reflect_of_natDegree_le _ _ hdegle,
        reciprocity_finset cs h x y hle _ (fun z => by rw [Set.Finite.mem_toFinset]; exact Iff.rfl)]

/-- The frozen `NormalizedKL` implies reader B's `IsKLFamily` (note B's order `(P, R)`). -/
theorem B_of_normalized (cs : CoxeterSystem M W) {R P : W → W → ℤ[X]}
    (h : NormalizedKL cs (R, P)) : ReaderB.IsKLFamily cs P R :=
  ⟨fun x => ⟨h.P_diagonal x, h.R_diagonal x⟩,
    fun x y hn => ⟨h.P_zero x y (fun h' => hn ((B_le_iff cs x y).mpr h')),
      h.R_zero x y (fun h' => hn ((B_le_iff cs x y).mpr h'))⟩,
    fun x y hle hne => by
      have hle' := (B_le_iff cs x y).mp hle
      exact coeff_bound (length_lt_of_bruhat_ne cs hle' hne) (h.P_degree x y hle' hne),
    fun s x y hy => h.R_recursion x y s hy,
    fun x y hle S hS => reciprocity_finset cs h x y ((B_le_iff cs x y).mp hle) S
      (fun z => by rw [hS, B_le_iff, B_le_iff])⟩

end Lib

/-! ### The closures -/

theorem closure_A_reading_KL_exists_unique_lib : type_of% @ReaderA.reading_KL_exists_unique := by
  intro B W _ M cs
  refine ⟨⟨_, _, A_of_normalized cs (constructed_normalizedKL cs)⟩, ?_⟩
  intro R P R₁ P₁ h h₁
  have := normalizedKL_unique cs (A_normalized cs h) (A_normalized cs h₁)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem closure_B_readingKLFamily_existsUnique_lib :
    type_of% @ReaderB.readingKLFamily_existsUnique := by
  intro B W _ M cs
  refine ⟨(CanonicalP.polynomial cs, OrdinaryR.polynomial cs),
    B_of_normalized cs (constructed_normalizedKL cs), ?_⟩
  intro PR hPR
  have := normalizedKL_unique cs (B_normalized cs (interval_set_finite cs) hPR)
    (constructed_normalizedKL cs)
  exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)

end KLClosure

#print axioms KLClosure.closure_A_reading_KL_exists_unique_lib
#print axioms KLClosure.closure_B_readingKLFamily_existsUnique_lib
