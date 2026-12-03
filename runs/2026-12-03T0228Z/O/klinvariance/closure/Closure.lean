import Readings.klinvariance
import ComparatorChallenges.KLInvariance

/-!
# Closure of the `klinvariance` readings against `OAI.KLInvariance.combinatorial_invariance`

Frozen: `klPolynomial cs = (klFamilies cs).2`, `klFamilies cs = Classical.epsilon (NormalizedKL cs)`.

## The epsilon selection (auditor's question)
* `klFamilies_eq` : any `NormalizedKL` family IS the selected one (`Classical.epsilon_spec` gives the
  selected family the property once one family has it; `normalized_unique` = `R_unique` +
  `P_unique` proves uniqueness, with NO finiteness hypothesis: the `finsum` junk case on an
  infinite interval is handled, `support_infinite_of_agree`).
* The readings quantify over families satisfying the readers' own predicates, so existence comes
  from their hypotheses via the bridges `A_normalized`, `B_normalized`, `C_normalized`; the
  closure needs only uniqueness (proved). Existence of a normalized family is not derivable from
  the frozen file and is not needed.
* If `NormalizedKL cs` were unsatisfiable, `klPolynomial cs` would be an arbitrary
  `Classical.choice` family and the frozen theorem would assert invariance of junk values (not
  vacuous, not meaningful). It is satisfiable in mathematics (the KL79 family; conditions checked
  below), but no Lean witness is given here.
* Conditions of `NormalizedKL` vs the paper's conventions: R-recursion for every `s` with `sy < y`
  and all `x` (standard, KL79 / Humphreys 7.5; `if ℓ(sx) < ℓ(x)` is exact since `ℓ(sx) ≠ ℓ(x)`);
  `R = P = 0` off Bruhat order; degree `2·natDegree P < ℓy − ℓx` for `x < y` (= `deg < d/2`; a zero
  P passes, harmless given uniqueness); reciprocity with `reflect d`, exact since `natDegree ≤ d`;
  `∑ᶠ` over the interval subtype (junk 0 on infinite support, never reached: intervals are finite,
  and uniqueness holds anyway). Bruhat order = refl-trans closure of `x → t x`, `ℓ x < ℓ(t x)`,
  identical to every reader's edge (`step_iff`). No discrepancy found.

## Links (reader theorem → status)
* `ReaderA.reading_main` → (a) `closure_A_main` (frozen theorem + `A_normalized` + `klPolynomial_eq`;
  Laurent `T d * invert` ↔ `reflect d` via `toLaurent_reflect_of_natDegree_le`).
* `ReaderA.reading_cor_all_subintervals` → P conjunct (a) `closure_A_cor_P` (frozen theorem on
  `restrictIso`); full statement closed modulo `RankInvariance` (`closure_A_cor`, R part by
  `R_invariance_of_rank`, using the finiteness that A's reciprocity clause carries).
* `ReaderA.reading_KL_exists_unique` → uniqueness (a) `closure_A_unique`; existence (c): no frozen
  statement (KL79 background, not claimed in scope doc 168; not derivable).
* `ReaderB.readingTheorem1_1` → closed modulo `BruhatIntervalsFinite` (`closure_B_main`): B's
  reciprocity quantifies over finsets enumerating the interval, vacuous on an infinite interval,
  so the bridge to `NormalizedKL` needs interval finiteness (subword property; strong exchange is
  absent from Mathlib).
* `ReaderB.readingCorollaryAllSubintervals` → modulo `BruhatIntervalsFinite` + `RankInvariance`
  (`closure_B_cor`).
* `ReaderB.readingKLFamily_existsUnique` → uniqueness modulo `BruhatIntervalsFinite`
  (`closure_B_unique`); existence (c), no frozen statement.
* `ReaderC.reading_thm_1_1` → (a) `closure_C_main`.
* `ReaderC.reading_cor_all_subintervals` → P conjunct closed (same proof as in `closure_C_cor`);
  full statement modulo `RankInvariance` (`closure_C_cor`).

## Named Props (c)
* `BruhatIntervalsFinite` : Bruhat intervals are finite (Björner–Brenti 2.2.9).
* `RankInvariance` : an order isomorphism of Bruhat intervals preserves `ℓ(b) − ℓ(u)`
  (gradedness / chain property, Björner–Brenti 2.2.6).
The R-polynomial invariance (corollary's R part) has no frozen statement and is not mentioned in
scope doc 168 (undisclosed omission of a paper corollary; it follows from the frozen theorem plus
`RankInvariance`, proved here as `R_invariance_of_rank`).
-/

namespace KLClosure

open Polynomial OAI.KLInvariance

universe u v u' v' a b c d

/-! ## 1. Generalities on the frozen Bruhat order -/

section General

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

theorem length_le_of_bruhatLE (cs : CoxeterSystem M W) {x y : W} (h : BruhatLE cs x y) :
    cs.length x ≤ cs.length y := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih => exact ih.trans step.1.le

theorem length_lt_of_bruhatLE_ne (cs : CoxeterSystem M W) {x y : W} (h : BruhatLE cs x y)
    (hne : x ≠ y) : cs.length x < cs.length y := by
  rcases h.cases_head with e | ⟨c, step, rest⟩
  · exact absurd e hne
  · exact lt_of_lt_of_le step.1 (length_le_of_bruhatLE cs rest)

/-- All three readers write the Bruhat edge as `∃ t, IsReflection t ∧ y = t * x ∧ ℓ x < ℓ y`. -/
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

/-- The finsum over the frozen interval subtype is the `finsum_mem` over the set. -/
theorem finsum_interval_eq (cs : CoxeterSystem M W) (x y : W) (f : W → ℤ[X]) :
    ∑ᶠ z : Interval cs x y, f z.val = ∑ᶠ z ∈ {z : W | BruhatLE cs x z ∧ BruhatLE cs z y}, f z :=
  finsum_set_coe_eq_finsum_mem (f := f) {z : W | BruhatLE cs x z ∧ BruhatLE cs z y}

end General

/-! ## 2. Polynomial helpers -/

theorem reflect_inj_aux {N : ℕ} {p q : ℤ[X]} (h : reflect N p = reflect N q) : p = q := by
  ext k
  have := congrArg (fun r => Polynomial.coeff r (revAt N k)) h
  simpa only [coeff_reflect, revAt_invol] using this

theorem natDegree_bound {p : ℤ[X]} {m n : ℕ} (hmn : m < n)
    (h : ∀ k, p.coeff k ≠ 0 → 2 * k + m < n) : 2 * p.natDegree < n - m := by
  by_cases hp : p = 0
  · subst hp; rw [natDegree_zero]; omega
  · have := h p.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hp); omega

theorem natDegree_bound' {p : ℤ[X]} {d : ℕ} (hd : 0 < d)
    (h : ∀ i : ℕ, d ≤ 2 * i → p.coeff i = 0) : 2 * p.natDegree < d := by
  by_cases hp : p = 0
  · subst hp; rw [natDegree_zero]; omega
  · by_contra hcon
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (h p.natDegree (by omega))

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

/-! ## 3. Uniqueness of normalized families (the auditor's question)

`klFamilies cs = Classical.epsilon (NormalizedKL cs)`. By `Classical.epsilon_spec`, as soon as ONE
family is normalized, the selected one is normalized too; with the uniqueness below, the selected
family is then THE family. So the readings (which quantify over families satisfying their own
predicates, i.e. carry existence as a hypothesis) need only uniqueness, which is proved here,
with no finiteness hypothesis on intervals (the `finsum` junk case is handled). -/

section Unique

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

theorem R_unique (cs : CoxeterSystem M W) {RP RP' : PolynomialFamilies W}
    (h : NormalizedKL cs RP) (h' : NormalizedKL cs RP') : RP.1 = RP'.1 := by
  suffices H : ∀ n, ∀ y : W, cs.length y = n → ∀ x, RP.1 x y = RP'.1 x y by
    funext x y; exact H _ y rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hy x
    by_cases hy1 : y = 1
    · subst hy1
      by_cases hx : x = 1
      · subst hx; rw [h.R_diagonal, h'.R_diagonal]
      · have hn : ¬ BruhatLE cs x 1 := by
          intro hle
          have := length_le_of_bruhatLE cs hle
          rw [cs.length_one] at this
          exact hx (cs.length_eq_zero_iff.mp (Nat.le_zero.mp this))
        rw [h.R_zero _ _ hn, h'.R_zero _ _ hn]
    · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hy1
      have hi' : cs.length (cs.simple i * y) < cs.length y := hi
      have IH : ∀ x', RP.1 x' (cs.simple i * y) = RP'.1 x' (cs.simple i * y) :=
        ih _ (hy ▸ hi') _ rfl
      rw [h.R_recursion x y i hi', h'.R_recursion x y i hi', IH, IH]

/-- If two functions agree off one point and have equal finsums with finite support, they agree
at that point too. -/
theorem eq_at_of_finsum_eq {α : Type*} [DecidableEq α] {f g : α → ℤ[X]} (a : α)
    (hfg : ∀ z, z ≠ a → f z = g z) (hfin : (Function.support g).Finite) :
    (∑ᶠ z, f z) - ∑ᶠ z, g z = f a - g a := by
  let s : Finset α := insert a hfin.toFinset
  have hsg : Function.support g ⊆ (s : Set α) := by
    intro z hz
    simp only [s, Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hz
  have hsf : Function.support f ⊆ (s : Set α) := by
    intro z hz
    simp only [s, Finset.coe_insert, Set.Finite.coe_toFinset]
    by_cases hz0 : z = a
    · exact Or.inl hz0
    · right
      rw [Function.mem_support, ← hfg z hz0]
      exact hz
  rw [finsum_eq_sum_of_support_subset f hsf, finsum_eq_sum_of_support_subset g hsg,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · intro z _ hz; rw [hfg z hz, sub_self]
  · intro ha; exact absurd (Finset.mem_insert_self _ _) ha

theorem support_infinite_of_agree {α : Type*} {f g : α → ℤ[X]} (a : α)
    (hfg : ∀ z, z ≠ a → f z = g z) (hfin : ¬ (Function.support g).Finite) :
    ¬ (Function.support f).Finite := by
  intro hf
  apply hfin
  apply (hf.insert a).subset
  intro z hz
  by_cases hz0 : z = a
  · exact Or.inl hz0
  · right
    rw [Function.mem_support, hfg z hz0]
    exact hz

theorem P_unique (cs : CoxeterSystem M W) {RP RP' : PolynomialFamilies W}
    (h : NormalizedKL cs RP) (h' : NormalizedKL cs RP') : RP.2 = RP'.2 := by
  classical
  have hR : RP.1 = RP'.1 := R_unique cs h h'
  suffices H : ∀ n, ∀ x y : W, cs.length y - cs.length x = n → RP.2 x y = RP'.2 x y by
    funext x y; exact H _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    by_cases hxy : BruhatLE cs x y
    swap
    · rw [h.P_zero _ _ hxy, h'.P_zero _ _ hxy]
    by_cases hxe : x = y
    · subst hxe; rw [h.P_diagonal, h'.P_diagonal]
    have hlt := length_lt_of_bruhatLE_ne cs hxy hxe
    let x0 : Interval cs x y := ⟨x, Relation.ReflTransGen.refl, hxy⟩
    let f : Interval cs x y → ℤ[X] := fun z => RP.1 x z.val * RP.2 z.val y
    let g : Interval cs x y → ℤ[X] := fun z => RP.1 x z.val * RP'.2 z.val y
    have hfg : ∀ z, z ≠ x0 → f z = g z := by
      intro z hz
      have hz' : z.val ≠ x := fun e => hz (Subtype.ext e)
      have h1 := length_lt_of_bruhatLE_ne cs z.2.1 (Ne.symm hz')
      have h2 := length_le_of_bruhatLE cs z.2.2
      have := ih (cs.length y - cs.length z.val) (by omega) z.val y rfl
      simp only [f, g, this]
    have recP : reflect (rankDifference cs x y) (RP.2 x y) = ∑ᶠ z, f z := h.reciprocity x y hxy
    have recP' : reflect (rankDifference cs x y) (RP'.2 x y) = ∑ᶠ z, g z := by
      have := h'.reciprocity x y hxy
      rw [← hR] at this
      exact this
    have hdeg := h.P_degree x y hxy hxe
    have hdeg' := h'.P_degree x y hxy hxe
    have hc : ∀ k, rankDifference cs x y ≤ 2 * k → (RP.2 x y).coeff k = 0 := fun k hk =>
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hc' : ∀ k, rankDifference cs x y ≤ 2 * k → (RP'.2 x y).coeff k = 0 := fun k hk =>
      coeff_eq_zero_of_natDegree_lt (by omega)
    by_cases hfin : (Function.support g).Finite
    · have hdiff := eq_at_of_finsum_eq x0 hfg hfin
      rw [← recP, ← recP'] at hdiff
      have hx0 : f x0 - g x0 = RP.2 x y - RP'.2 x y := by
        simp only [f, g, x0, h.R_diagonal, one_mul]
      rw [hx0] at hdiff
      ext k
      have hk := congrArg (fun p => Polynomial.coeff p (revAt (rankDifference cs x y) k)) hdiff
      simp only [coeff_sub, coeff_reflect, revAt_invol] at hk
      by_cases hk2 : rankDifference cs x y ≤ 2 * k
      · rw [hc k hk2, hc' k hk2]
      · rw [revAt_le (by omega : k ≤ rankDifference cs x y)] at hk
        rw [hc (rankDifference cs x y - k) (by omega), hc' (rankDifference cs x y - k) (by omega),
          sub_zero] at hk
        exact sub_eq_zero.mp hk
    · have hfin' := support_infinite_of_agree x0 hfg hfin
      rw [finsum_of_infinite_support hfin'] at recP
      rw [finsum_of_infinite_support hfin] at recP'
      exact reflect_inj_aux (recP.trans recP'.symm)

theorem normalized_unique (cs : CoxeterSystem M W) {RP RP' : PolynomialFamilies W}
    (h : NormalizedKL cs RP) (h' : NormalizedKL cs RP') : RP = RP' :=
  Prod.ext (R_unique cs h h') (P_unique cs h h')

/-- `epsilon_spec` + uniqueness: any normalized family IS the selected one. -/
theorem klFamilies_eq (cs : CoxeterSystem M W) {RP : PolynomialFamilies W}
    (h : NormalizedKL cs RP) : klFamilies cs = RP :=
  normalized_unique cs (Classical.epsilon_spec ⟨RP, h⟩) h

theorem klPolynomial_eq (cs : CoxeterSystem M W) {R P : W → W → ℤ[X]}
    (h : NormalizedKL cs (R, P)) (x y : W) : klPolynomial cs x y = P x y := by
  unfold klPolynomial
  rw [klFamilies_eq cs h]

end Unique

/-! ## 4. Order isomorphisms: transport and restriction -/

section Iso

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}

/-- Transport an isomorphism between reader intervals (subtypes of `W`, `W'` with a reader order
equivalent to Bruhat order) to an `OrderIso` of the frozen intervals; values are kept. -/
def toFrozenIso (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {u b : W} {u' b' : W'}
    (p : W → Prop) (p' : W' → Prop) (hp : ∀ z, p z ↔ BruhatLE cs u z ∧ BruhatLE cs z b)
    (hp' : ∀ z, p' z ↔ BruhatLE cs' u' z ∧ BruhatLE cs' z b')
    (e : {z // p z} ≃ {z // p' z})
    (he : ∀ x y : {z // p z}, BruhatLE cs x.val y.val ↔ BruhatLE cs' (e x).val (e y).val) :
    Interval cs u b ≃o Interval cs' u' b' where
  toFun z := ⟨(e ⟨z.val, (hp _).mpr z.2⟩).val, (hp' _).mp (e _).2⟩
  invFun z := ⟨(e.symm ⟨z.val, (hp' _).mpr z.2⟩).val, (hp _).mp (e.symm _).2⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp
  map_rel_iff' := by
    intro x y
    exact (he ⟨x.val, (hp _).mpr x.2⟩ ⟨y.val, (hp _).mpr y.2⟩).symm

/-- Restriction of an interval isomorphism to the subinterval `[x, y]`. -/
def restrictIso (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {u b : W} {u' b' : W'}
    (ι : Interval cs u b ≃o Interval cs' u' b') (x y : Interval cs u b) :
    Interval cs x.val y.val ≃o Interval cs' (ι x).val (ι y).val where
  toFun z :=
    let w : Interval cs u b := ⟨z.val, x.2.1.trans z.2.1, z.2.2.trans y.2.2⟩
    ⟨(ι w).val, ι.le_iff_le.mpr (show x ≤ w from z.2.1), ι.le_iff_le.mpr (show w ≤ y from z.2.2)⟩
  invFun z :=
    let w : Interval cs' u' b' := ⟨z.val, (ι x).2.1.trans z.2.1, z.2.2.trans (ι y).2.2⟩
    ⟨(ι.symm w).val, (OrderIso.le_symm_apply ι).mpr (show ι x ≤ w from z.2.1),
      (OrderIso.symm_apply_le ι).mpr (show w ≤ ι y from z.2.2)⟩
  left_inv z := by
    apply Subtype.ext
    have h1 := congrArg Subtype.val
      (ι.symm_apply_apply (⟨z.val, x.2.1.trans z.2.1, z.2.2.trans y.2.2⟩ : Interval cs u b))
    exact h1
  right_inv z := by
    apply Subtype.ext
    have h1 := congrArg Subtype.val (ι.apply_symm_apply
      (⟨z.val, (ι x).2.1.trans z.2.1, z.2.2.trans (ι y).2.2⟩ : Interval cs' u' b'))
    exact h1
  map_rel_iff' := by
    intro z z'
    exact ι.le_iff_le

/-- `cor:all-subintervals`, P part, in the frozen model: a consequence of the frozen theorem
applied to the restricted isomorphism. -/
theorem frozen_all_subintervals (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {u b : W}
    {u' b' : W'} (ι : Interval cs u b ≃o Interval cs' u' b') (x y : Interval cs u b) (hxy : x ≤ y) :
    klPolynomial cs x.val y.val = klPolynomial cs' (ι x).val (ι y).val :=
  combinatorial_invariance cs cs' hxy (ι.le_iff_le.mpr hxy) (restrictIso cs cs' ι x y)

end Iso

/-! ## 5. Reader A -/

section ReaderABridge

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

theorem A_le_iff (cs : CoxeterSystem M W) (x y : W) : ReaderA.bruhatLE cs x y ↔ BruhatLE cs x y :=
  rtg_iff_of_step cs (fun a c => step_iff cs a c) x y

theorem A_lt_iff (cs : CoxeterSystem M W) (x y : W) :
    ReaderA.bruhatLT cs x y ↔ BruhatLE cs x y ∧ x ≠ y :=
  transGen_iff_of_step cs (fun a c => step_iff cs a c) x y

theorem A_simple_lt (cs : CoxeterSystem M W) (i : B) (x : W)
    (h : cs.length (cs.simple i * x) < cs.length x) : ReaderA.bruhatLT cs (cs.simple i * x) x :=
  Relation.TransGen.single
    ⟨cs.simple i, cs.isReflection_simple i, (cs.simple_mul_simple_cancel_left i).symm, h⟩

/-- Reader A's `IsKLFamily` implies the frozen `NormalizedKL` (for the same `(R, P)`). -/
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
    natDegree_bound (length_lt_of_bruhatLE_ne cs hle hne)
      (hKL.P_deg x y ((A_lt_iff cs x y).mpr ⟨hle, hne⟩))
  reciprocity x y hle := by
    obtain ⟨F, hF, heq⟩ := hKL.reciprocity x y ((A_le_iff cs x y).mpr hle)
    have hl := length_le_of_bruhatLE cs hle
    have hd : ((cs.length y : ℤ) - (cs.length x : ℤ)) = ((cs.length y - cs.length x : ℕ) : ℤ) := by
      omega
    rw [hd] at heq
    have hdegle : (P x y).natDegree ≤ cs.length y - cs.length x := by
      by_cases hxe : x = y
      · subst hxe; rw [hKL.P_self]; simp
      · have := natDegree_bound (length_lt_of_bruhatLE_ne cs hle hxe)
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

end ReaderABridge

section ReaderAClosure

theorem closure_A_main : type_of% @ReaderA.reading_main := by
  intro B W _ M B' W' _ M' cs cs' u b u' b' hub hub' ι R P R' P' hKL hKL'
  have key := combinatorial_invariance cs cs' ((A_le_iff cs u b).mp hub)
    ((A_le_iff cs' u' b').mp hub')
    (toFrozenIso cs cs' (fun z => ReaderA.bruhatLE cs u z ∧ ReaderA.bruhatLE cs z b)
      (fun z => ReaderA.bruhatLE cs' u' z ∧ ReaderA.bruhatLE cs' z b')
      (fun z => by rw [A_le_iff, A_le_iff]) (fun z => by rw [A_le_iff, A_le_iff]) ι.toEquiv
      (fun x y => by rw [← A_le_iff, ← A_le_iff]; exact ι.le_iff_le.symm))
  rwa [klPolynomial_eq cs (A_normalized cs hKL), klPolynomial_eq cs' (A_normalized cs' hKL')] at key

/-- P part of reader A's corollary (closed; the R part needs `RankInvariance`, see below). -/
theorem closure_A_cor_P {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') (u b : W) (u' b' : W')
    (ι : ReaderA.BruhatInterval cs u b ≃o ReaderA.BruhatInterval cs' u' b')
    (R P : W → W → ℤ[X]) (R' P' : W' → W' → ℤ[X])
    (hKL : ReaderA.IsKLFamily cs R P) (hKL' : ReaderA.IsKLFamily cs' R' P') :
    ∀ x y : ReaderA.BruhatInterval cs u b, x ≤ y → P x.1 y.1 = P' (ι x).1 (ι y).1 := by
  intro x y hxy
  let ι0 := toFrozenIso cs cs' (fun z => ReaderA.bruhatLE cs u z ∧ ReaderA.bruhatLE cs z b)
      (fun z => ReaderA.bruhatLE cs' u' z ∧ ReaderA.bruhatLE cs' z b')
      (fun z => by rw [A_le_iff, A_le_iff]) (fun z => by rw [A_le_iff, A_le_iff]) ι.toEquiv
      (fun x y => by rw [← A_le_iff, ← A_le_iff]; exact ι.le_iff_le.symm)
  have key := frozen_all_subintervals cs cs' ι0
    ⟨x.1, (A_le_iff _ _ _).mp x.2.1, (A_le_iff _ _ _).mp x.2.2⟩
    ⟨y.1, (A_le_iff _ _ _).mp y.2.1, (A_le_iff _ _ _).mp y.2.2⟩ ((A_le_iff _ _ _).mp hxy)
  rw [klPolynomial_eq cs (A_normalized cs hKL), klPolynomial_eq cs' (A_normalized cs' hKL')] at key
  exact key

/-- Uniqueness half of `ReaderA.reading_KL_exists_unique` (closed). -/
theorem closure_A_unique {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ R P R₁ P₁ : W → W → ℤ[X], ReaderA.IsKLFamily cs R P → ReaderA.IsKLFamily cs R₁ P₁ →
      R = R₁ ∧ P = P₁ := by
  intro R P R₁ P₁ h h₁
  have := normalized_unique cs (A_normalized cs h) (A_normalized cs h₁)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end ReaderAClosure

/-! ## 6. Named Props (open facts the closure is stated modulo) -/

/-- (c) Finiteness of Bruhat intervals (Björner–Brenti Prop. 2.2.9 via the subword property; needs
the strong exchange condition, absent from Mathlib). Needed only for reader B, whose reciprocity
clause is vacuous on an infinite interval. -/
def BruhatIntervalsFinite.{a1, a2} : Prop :=
  ∀ {B : Type a1} {W : Type a2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x y : W),
    Set.Finite {z : W | BruhatLE cs x z ∧ BruhatLE cs z y}

/-! ## 7. Reader B -/

section ReaderBBridge

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

theorem B_le_iff (cs : CoxeterSystem M W) (x y : W) : ReaderB.bruhatLE cs x y ↔ BruhatLE cs x y :=
  rtg_iff_of_step cs (fun a c => step_iff cs a c) x y

/-- Reader B's family is normalized, PROVIDED the intervals of `cs` are finite. -/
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
    P_degree := fun x y hle hne => natDegree_bound (length_lt_of_bruhatLE_ne cs hle hne)
      (h3 x y ((B_le_iff cs x y).mpr hle) hne)
    reciprocity := fun x y hle => by
      have h := h5 x y ((B_le_iff cs x y).mpr hle) (hfin x y).toFinset
        (fun z => by rw [Set.Finite.mem_toFinset, B_le_iff, B_le_iff]; exact Iff.rfl)
      show reflect (cs.length y - cs.length x) (P x y) =
        ∑ᶠ z : Interval cs x y, R x z.val * P z.val y
      rw [h, finsum_interval_eq cs x y (fun z => R x z * P z y), ← finsum_mem_coe_finset,
        Set.Finite.coe_toFinset] }

end ReaderBBridge

theorem closure_B_main.{a1, a2, a3, a4} (hfin : BruhatIntervalsFinite.{a1, a3})
    (hfin' : BruhatIntervalsFinite.{a2, a4}) :
    type_of% @ReaderB.readingTheorem1_1.{a1, a2, a3, a4} := by
  intro B B' W W' _ _ M M' cs cs' u b u' b' hub hub' ι P R P' R' hKL hKL'
  have key := combinatorial_invariance cs cs' ((B_le_iff cs u b).mp hub)
    ((B_le_iff cs' u' b').mp hub')
    (toFrozenIso cs cs' (fun z => ReaderB.bruhatLE cs u z ∧ ReaderB.bruhatLE cs z b)
      (fun z => ReaderB.bruhatLE cs' u' z ∧ ReaderB.bruhatLE cs' z b')
      (fun z => by rw [B_le_iff, B_le_iff]) (fun z => by rw [B_le_iff, B_le_iff]) ι.toEquiv
      (fun x y => by rw [← B_le_iff, ← B_le_iff]; exact ι.map_rel_iff.symm))
  rwa [klPolynomial_eq cs (B_normalized cs (hfin cs) hKL),
    klPolynomial_eq cs' (B_normalized cs' (hfin' cs') hKL')] at key

/-- Uniqueness half of `ReaderB.readingKLFamily_existsUnique`, modulo interval finiteness. -/
theorem closure_B_unique.{a1, a2} (hfin : BruhatIntervalsFinite.{a1, a2}) {B : Type a1}
    {W : Type a2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (PR PR' : (W → W → ℤ[X]) × (W → W → ℤ[X])) (h : ReaderB.IsKLFamily cs PR.1 PR.2)
    (h' : ReaderB.IsKLFamily cs PR'.1 PR'.2) : PR = PR' := by
  have := normalized_unique cs (B_normalized cs (hfin cs) h) (B_normalized cs (hfin cs) h')
  exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)

/-! ## 8. Reader C -/

section ReaderCBridge

variable {B : Type} {W : Type} [Group W] {M : CoxeterMatrix B}

theorem C_le_iff (cs : CoxeterSystem M W) (x y : W) : ReaderC.BruhatLE M cs x y ↔ BruhatLE cs x y :=
  rtg_iff_of_step cs (fun a c => step_iff cs a c) x y

theorem C_normalized (cs : CoxeterSystem M W) {P R : W → W → ℤ[X]}
    (hPR : ReaderC.IsKLPair M cs P R) : NormalizedKL cs (R, P) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hPR
  exact {
    R_diagonal := fun x => (h1 x).2
    R_zero := fun x y hn => (h2 x y (fun h => hn ((C_le_iff cs x y).mp h))).2
    R_recursion := fun x y i hy => h4 i x y hy
    P_diagonal := fun x => (h1 x).1
    P_zero := fun x y hn => (h2 x y (fun h => hn ((C_le_iff cs x y).mp h))).1
    P_degree := fun x y hle hne => natDegree_bound' (d := cs.length y - cs.length x)
      (by have := length_lt_of_bruhatLE_ne cs hle hne; omega)
      (h3 x y ((C_le_iff cs x y).mpr hle) hne)
    reciprocity := fun x y hle => by
      have h := (h5 x y ((C_le_iff cs x y).mpr hle)).2
      show reflect (cs.length y - cs.length x) (P x y) =
        ∑ᶠ z : Interval cs x y, R x z.val * P z.val y
      rw [h, finsum_interval_eq cs x y (fun z => R x z * P z y)]
      simp only [C_le_iff] }

end ReaderCBridge

theorem closure_C_main : type_of% @ReaderC.reading_thm_1_1 := by
  intro B B' W W' _ _ M M' cs cs' u b u' b' hub hub' P R hPR P' R' hPR' hiso
  obtain ⟨e, he⟩ := hiso
  have key := combinatorial_invariance cs cs' ((C_le_iff cs u b).mp hub)
    ((C_le_iff cs' u' b').mp hub')
    (toFrozenIso cs cs' (fun z => ReaderC.BruhatLE M cs u z ∧ ReaderC.BruhatLE M cs z b)
      (fun z => ReaderC.BruhatLE M' cs' u' z ∧ ReaderC.BruhatLE M' cs' z b')
      (fun z => by rw [C_le_iff, C_le_iff]) (fun z => by rw [C_le_iff, C_le_iff]) e
      (fun x y => by rw [← C_le_iff, ← C_le_iff]; exact he x y))
  rwa [klPolynomial_eq cs (C_normalized cs hPR), klPolynomial_eq cs' (C_normalized cs' hPR')] at key

/-! ## 9. The R part of the corollary, reduced to rank invariance -/

/-- (c) Rank invariance: an order isomorphism of Bruhat intervals preserves `ℓ(b) - ℓ(u)`
(gradedness of Bruhat intervals, the chain property, Björner–Brenti Thm 2.2.6; needs the subword
property / strong exchange, absent from Mathlib). -/
def RankInvariance.{a1, a2, a3, a4} : Prop :=
  ∀ {B : Type a1} {W : Type a2} [Group W] {M : CoxeterMatrix B}
    {B' : Type a3} {W' : Type a4} [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {u b : W} {u' b' : W'},
    BruhatLE cs u b → (Interval cs u b ≃o Interval cs' u' b') →
      rankDifference cs u b = rankDifference cs' u' b'

section RInv

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}

/-- R-invariance on all subintervals, from the frozen theorem, rank invariance and finiteness of
the intervals of the second system. -/
theorem R_invariance_of_rank (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    {RP : PolynomialFamilies W} {RP' : PolynomialFamilies W'}
    (hN : NormalizedKL cs RP) (hN' : NormalizedKL cs' RP')
    (hrank : RankInvariance.{u, v, u', v'})
    (hfin' : ∀ x y : W', Set.Finite {z : W' | BruhatLE cs' x z ∧ BruhatLE cs' z y})
    {u b : W} {u' b' : W'} (ι : Interval cs u b ≃o Interval cs' u' b') :
    ∀ x y : Interval cs u b, x ≤ y → RP.1 x.val y.val = RP'.1 (ι x).val (ι y).val := by
  classical
  have hPinv : ∀ a c : Interval cs u b, a ≤ c → RP.2 a.val c.val = RP'.2 (ι a).val (ι c).val := by
    intro a c hac
    have := frozen_all_subintervals cs cs' ι a c hac
    unfold klPolynomial at this
    rwa [klFamilies_eq cs hN, klFamilies_eq cs' hN'] at this
  suffices H : ∀ n, ∀ x y : Interval cs u b, x ≤ y → cs.length y.val - cs.length x.val = n →
      RP.1 x.val y.val = RP'.1 (ι x).val (ι y).val from fun x y h => H _ x y h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hxy hn
    by_cases hxe : x = y
    · subst hxe; rw [hN.R_diagonal, hN'.R_diagonal]
    let ρ := restrictIso cs cs' ι x y
    let top : Interval cs x.val y.val := ⟨y.val, hxy, Relation.ReflTransGen.refl⟩
    let emb : Interval cs x.val y.val → Interval cs u b :=
      fun z => ⟨z.val, x.2.1.trans z.2.1, z.2.2.trans y.2.2⟩
    let f : Interval cs x.val y.val → ℤ[X] := fun z => RP.1 x.val z.val * RP.2 z.val y.val
    let g' : Interval cs' (ι x).val (ι y).val → ℤ[X] :=
      fun z => RP'.1 (ι x).val z.val * RP'.2 z.val (ι y).val
    let g : Interval cs x.val y.val → ℤ[X] := fun z => g' (ρ z)
    have hfg : ∀ z, z ≠ top → f z = g z := by
      intro z hz
      have hzv : z.val ≠ y.val := fun e => hz (Subtype.ext e)
      have h1 := length_lt_of_bruhatLE_ne cs z.2.2 hzv
      have h2 := length_le_of_bruhatLE cs z.2.1
      have eR := ih (cs.length z.val - cs.length x.val) (by omega) x (emb z) z.2.1 rfl
      have eP := hPinv (emb z) y z.2.2
      show RP.1 x.val z.val * RP.2 z.val y.val =
        RP'.1 (ι x).val (ι (emb z)).val * RP'.2 (ι (emb z)).val (ι y).val
      rw [← eR, ← eP]
    have r1 : reflect (rankDifference cs x.val y.val) (RP.2 x.val y.val) = ∑ᶠ z, f z :=
      hN.reciprocity _ _ hxy
    have r2 : reflect (rankDifference cs' (ι x).val (ι y).val) (RP'.2 (ι x).val (ι y).val) =
        ∑ᶠ z, g' z := hN'.reciprocity _ _ (ι.le_iff_le.mpr hxy)
    have r2' : ∑ᶠ z, g z = ∑ᶠ z, g' z := finsum_comp_equiv ρ.toEquiv (f := g')
    have hd : rankDifference cs x.val y.val = rankDifference cs' (ι x).val (ι y).val :=
      hrank cs cs' hxy ρ
    have hP := hPinv x y hxy
    have : Finite (Interval cs' (ι x).val (ι y).val) := (hfin' _ _).to_subtype
    have : Finite (Interval cs x.val y.val) := Finite.of_equiv _ ρ.symm.toEquiv
    have hdiff := eq_at_of_finsum_eq top hfg (Set.toFinite _)
    rw [← r1, r2', ← r2, ← hd, ← hP, sub_self] at hdiff
    have htop : f top - g top = RP.1 x.val y.val - RP'.1 (ι x).val (ι y).val := by
      show RP.1 x.val y.val * RP.2 y.val y.val -
        RP'.1 (ι x).val (ι y).val * RP'.2 (ι y).val (ι y).val = _
      rw [hN.P_diagonal, hN'.P_diagonal, mul_one, mul_one]
    rw [htop] at hdiff
    exact sub_eq_zero.mp hdiff.symm

end RInv

theorem A_fin {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {R P : W → W → ℤ[X]} (hKL : ReaderA.IsKLFamily cs R P) (x y : W) :
    Set.Finite {z : W | BruhatLE cs x z ∧ BruhatLE cs z y} := by
  by_cases hxy : BruhatLE cs x y
  · obtain ⟨F, hF, -⟩ := hKL.reciprocity x y ((A_le_iff cs x y).mpr hxy)
    apply F.finite_toSet.subset
    intro z hz
    rw [Finset.mem_coe, hF, A_le_iff, A_le_iff]
    exact hz
  · apply Set.finite_empty.subset
    intro z hz
    exact absurd (hz.1.trans hz.2) hxy

theorem C_fin {B : Type} {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {P R : W → W → ℤ[X]} (hPR : ReaderC.IsKLPair M cs P R) (x y : W) :
    Set.Finite {z : W | BruhatLE cs x z ∧ BruhatLE cs z y} := by
  obtain ⟨-, -, -, -, h5⟩ := hPR
  by_cases hxy : BruhatLE cs x y
  · apply (h5 x y ((C_le_iff cs x y).mpr hxy)).1.subset
    intro z hz
    exact ⟨(C_le_iff cs _ _).mpr hz.1, (C_le_iff cs _ _).mpr hz.2⟩
  · apply Set.finite_empty.subset
    intro z hz
    exact absurd (hz.1.trans hz.2) hxy

/-! ## 10. The corollaries (P part closed; R part modulo `RankInvariance`) -/

theorem closure_A_cor.{a1, a2, a3, a4} (hrank : RankInvariance.{a1, a2, a3, a4}) :
    type_of% @ReaderA.reading_cor_all_subintervals.{a1, a2, a3, a4} := by
  intro B W _ M B' W' _ M' cs cs' u b u' b' ι R P R' P' hKL hKL' x y hxy
  refine ⟨closure_A_cor_P cs cs' u b u' b' ι R P R' P' hKL hKL' x y hxy, ?_⟩
  let ι0 := toFrozenIso cs cs' (fun z => ReaderA.bruhatLE cs u z ∧ ReaderA.bruhatLE cs z b)
      (fun z => ReaderA.bruhatLE cs' u' z ∧ ReaderA.bruhatLE cs' z b')
      (fun z => by rw [A_le_iff, A_le_iff]) (fun z => by rw [A_le_iff, A_le_iff]) ι.toEquiv
      (fun x y => by rw [← A_le_iff, ← A_le_iff]; exact ι.le_iff_le.symm)
  exact R_invariance_of_rank cs cs' (A_normalized cs hKL) (A_normalized cs' hKL') hrank
    (A_fin cs' hKL') ι0
    ⟨x.1, (A_le_iff _ _ _).mp x.2.1, (A_le_iff _ _ _).mp x.2.2⟩
    ⟨y.1, (A_le_iff _ _ _).mp y.2.1, (A_le_iff _ _ _).mp y.2.2⟩ ((A_le_iff _ _ _).mp hxy)

theorem closure_B_cor.{a1, a2, a3, a4} (hfin : BruhatIntervalsFinite.{a1, a3})
    (hfin' : BruhatIntervalsFinite.{a2, a4}) (hrank : RankInvariance.{a1, a3, a2, a4}) :
    type_of% @ReaderB.readingCorollaryAllSubintervals.{a1, a2, a3, a4} := by
  intro B B' W W' _ _ M M' cs cs' u b u' b' _ _ ι P R P' R' hKL hKL' x y hxy
  let ι0 := toFrozenIso cs cs' (fun z => ReaderB.bruhatLE cs u z ∧ ReaderB.bruhatLE cs z b)
      (fun z => ReaderB.bruhatLE cs' u' z ∧ ReaderB.bruhatLE cs' z b')
      (fun z => by rw [B_le_iff, B_le_iff]) (fun z => by rw [B_le_iff, B_le_iff]) ι.toEquiv
      (fun x y => by rw [← B_le_iff, ← B_le_iff]; exact ι.map_rel_iff.symm)
  let x0 : Interval cs u b := ⟨x.1, (B_le_iff _ _ _).mp x.2.1, (B_le_iff _ _ _).mp x.2.2⟩
  let y0 : Interval cs u b := ⟨y.1, (B_le_iff _ _ _).mp y.2.1, (B_le_iff _ _ _).mp y.2.2⟩
  have hxy0 : x0 ≤ y0 := (B_le_iff _ _ _).mp hxy
  have hN := B_normalized cs (hfin cs) hKL
  have hN' := B_normalized cs' (hfin' cs') hKL'
  have keyP := frozen_all_subintervals cs cs' ι0 x0 y0 hxy0
  rw [klPolynomial_eq cs hN, klPolynomial_eq cs' hN'] at keyP
  exact ⟨keyP, R_invariance_of_rank cs cs' hN hN' hrank (hfin' cs') ι0 x0 y0 hxy0⟩

theorem closure_C_cor (hrank : RankInvariance.{0, 0, 0, 0}) :
    type_of% @ReaderC.reading_cor_all_subintervals := by
  intro B B' W W' _ _ M M' cs cs' u b u' b' P R hPR P' R' hPR' e he x y hxy
  let ι0 := toFrozenIso cs cs' (fun z => ReaderC.BruhatLE M cs u z ∧ ReaderC.BruhatLE M cs z b)
      (fun z => ReaderC.BruhatLE M' cs' u' z ∧ ReaderC.BruhatLE M' cs' z b')
      (fun z => by rw [C_le_iff, C_le_iff]) (fun z => by rw [C_le_iff, C_le_iff]) e
      (fun x y => by rw [← C_le_iff, ← C_le_iff]; exact he x y)
  let x0 : Interval cs u b := ⟨x.1, (C_le_iff _ _ _).mp x.2.1, (C_le_iff _ _ _).mp x.2.2⟩
  let y0 : Interval cs u b := ⟨y.1, (C_le_iff _ _ _).mp y.2.1, (C_le_iff _ _ _).mp y.2.2⟩
  have hxy0 : x0 ≤ y0 := (C_le_iff _ _ _).mp hxy
  have hN := C_normalized cs hPR
  have hN' := C_normalized cs' hPR'
  have keyP := frozen_all_subintervals cs cs' ι0 x0 y0 hxy0
  rw [klPolynomial_eq cs hN, klPolynomial_eq cs' hN'] at keyP
  exact ⟨keyP, R_invariance_of_rank cs cs' hN hN' hrank (C_fin cs' hPR') ι0 x0 y0 hxy0⟩

end KLClosure

#print axioms KLClosure.normalized_unique
#print axioms KLClosure.klFamilies_eq
#print axioms KLClosure.closure_A_main
#print axioms KLClosure.closure_A_cor_P
#print axioms KLClosure.closure_A_cor
#print axioms KLClosure.closure_A_unique
#print axioms KLClosure.closure_B_main
#print axioms KLClosure.closure_B_cor
#print axioms KLClosure.closure_B_unique
#print axioms KLClosure.closure_C_main
#print axioms KLClosure.closure_C_cor
