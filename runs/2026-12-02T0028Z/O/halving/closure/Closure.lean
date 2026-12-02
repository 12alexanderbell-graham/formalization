import Readings.halving
import ComparatorChallenges.HalvingLines

/-! # Target O, family O74 (scope document 183): power savings for planar halving lines. Closures of the three blind
readings' Theorem 1.1 against the frozen comparator statement `OAI.PlanarHalving.power_bounds` (first conjunct)
(run 2026-12-02T0028Z).

Bridge: a reader's finite set `P` is enumerated by `P.equivFin`; the frozen ordered index pairs `i < j` whose two side
counts are `(n - 2) / 2` are in bijection with the reader's unordered halving pairs (`pairs_card`, `pairs_card_sym2`);
`(n - 2) / 2 = c ↔ 2 c + 2 = n` for even `n ≥ 2`; the count on the other side of the line `pq` is the left count of
`qp` (`orient` is antisymmetric); "no three collinear" (Mathlib's `Collinear` for readers A, B; the determinant for C)
gives the frozen `GeneralPosition`. Not closed here: the readers' Theorem 1.2 (switches defined by the sweep of marked
sets, against OpenAI's count of pairs with `k - 1` points below at their slope) and the Corollary (no frozen
statement): `validation/EXTERNAL_O.md`, row O74. -/

open OAI.PlanarHalving Finset
open scoped Classical

namespace TargetO.Halving

noncomputable def enum (P : Finset (ℝ × ℝ)) (i : Fin P.card) : ℝ × ℝ := (P.equivFin.symm i : ℝ × ℝ)

theorem enum_mem (P : Finset (ℝ × ℝ)) (i : Fin P.card) : enum P i ∈ P := (P.equivFin.symm i).2

theorem enum_injective (P : Finset (ℝ × ℝ)) : Function.Injective (enum P) := by
  intro i j h
  exact P.equivFin.symm.injective (Subtype.ext h)

theorem enum_surj (P : Finset (ℝ × ℝ)) {p : ℝ × ℝ} (hp : p ∈ P) : enum P (P.equivFin ⟨p, hp⟩) = p := by
  simp [enum]

/-- Counting a predicate of points over the enumeration. -/
theorem count_enum (P : Finset (ℝ × ℝ)) (q : ℝ × ℝ → Prop) [DecidablePred q] :
    (univ.filter (fun l : Fin P.card => q (enum P l))).card = (P.filter q).card := by
  refine Finset.card_bij (fun l _ => enum P l) (fun l hl => ?_) (fun a _ b _ h => enum_injective P h)
    (fun p hp => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hl
    exact mem_filter.mpr ⟨enum_mem P l, hl⟩
  · obtain ⟨hpP, hq⟩ := mem_filter.mp hp
    exact ⟨P.equivFin ⟨p, hpP⟩, by simp [enum_surj P hpP, hq], enum_surj P hpP⟩

/-- Ordered index pairs `i < j` and unordered pairs of distinct points, for a symmetric predicate. -/
theorem pairs_card (P : Finset (ℝ × ℝ)) (H : ℝ × ℝ → ℝ × ℝ → Prop)
    (hsymm : ∀ p q, H p q → H q p) :
    (univ.filter (fun ij : Fin P.card × Fin P.card => ij.1 < ij.2 ∧ H (enum P ij.1) (enum P ij.2))).card =
      ((P.powersetCard 2).filter (fun s => ∃ p q, s = {p, q} ∧ p ≠ q ∧ H p q)).card := by
  classical
  refine Finset.card_bij (fun (ij : Fin P.card × Fin P.card) _ => ({enum P ij.1, enum P ij.2} : Finset (ℝ × ℝ))) ?_ ?_ ?_
  · intro ij hij
    simp only [mem_filter, mem_univ, true_and] at hij
    have hne : enum P ij.1 ≠ enum P ij.2 := fun h => (ne_of_lt hij.1) (enum_injective P h)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, _, _, rfl, hne, hij.2⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact enum_mem P _
    · rw [mem_singleton.mp hx]; exact enum_mem P _
  · intro a ha b hb hab
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have hS := congrArg (fun s : Finset (ℝ × ℝ) => (s : Set (ℝ × ℝ))) hab
    simp only [coe_insert, coe_singleton] at hS
    rcases (Set.pair_eq_pair_iff).mp hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (enum_injective P h1) (enum_injective P h2)
    · have e1 := enum_injective P h1
      have e2 := enum_injective P h2
      exact absurd (e1 ▸ e2 ▸ ha.1) (lt_asymm hb.1)
  · intro s hs
    obtain ⟨hsP, p, q, rfl, hne, hH⟩ := mem_filter.mp hs
    have hsub := (mem_powersetCard.mp hsP).1
    have hp : p ∈ P := hsub (mem_insert_self _ _)
    have hq : q ∈ P := hsub (mem_insert_of_mem (mem_singleton_self _))
    have hij : P.equivFin ⟨p, hp⟩ ≠ P.equivFin ⟨q, hq⟩ := fun h => hne (by simpa using h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(P.equivFin ⟨p, hp⟩, P.equivFin ⟨q, hq⟩), by simp [h, enum_surj P hp, enum_surj P hq, hH],
        by simp [enum_surj P hp, enum_surj P hq]⟩
    · exact ⟨(P.equivFin ⟨q, hq⟩, P.equivFin ⟨p, hp⟩), by simp [h, enum_surj P hp, enum_surj P hq, hsymm p q hH],
        by simp [enum_surj P hp, enum_surj P hq, pair_comm]⟩

theorem orient_swap (p q r : ℝ × ℝ) : orient q p r = - orient p q r := by unfold orient; ring

theorem filter_swap_pos (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) :
    P.filter (fun r => 0 < orient q p r) = P.filter (fun r => orient p q r < 0) :=
  filter_congr (fun r _ => by rw [orient_swap, neg_pos])

theorem filter_swap_neg (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) :
    P.filter (fun r => orient q p r < 0) = P.filter (fun r => 0 < orient p q r) :=
  filter_congr (fun r _ => by rw [orient_swap, neg_lt_zero])

/-- The frozen halving condition at an index pair, in counts over `P`. -/
theorem frozen_cond (P : Finset (ℝ × ℝ)) (hev : Even P.card) (hn : 2 ≤ P.card) (i j : Fin P.card) :
    (sideCount (enum P) i j = (P.card - 2) / 2 ∧ sideCount (enum P) j i = (P.card - 2) / 2) ↔
      (2 * (P.filter (fun r => 0 < orient (enum P i) (enum P j) r)).card + 2 = P.card ∧
       2 * (P.filter (fun r => orient (enum P i) (enum P j) r < 0)).card + 2 = P.card) := by
  have h1 : sideCount (enum P) i j = (P.filter (fun r => 0 < orient (enum P i) (enum P j) r)).card := by
    unfold sideCount; exact count_enum P (fun r => 0 < orient (enum P i) (enum P j) r)
  have h2 : sideCount (enum P) j i = (P.filter (fun r => orient (enum P i) (enum P j) r < 0)).card := by
    unfold sideCount
    rw [count_enum P (fun r => 0 < orient (enum P j) (enum P i) r)]
    rw [filter_swap_pos]
  rw [h1, h2]
  obtain ⟨k, hk⟩ := hev
  omega

/-- No three collinear in Mathlib's sense gives a nonzero orientation determinant. -/
theorem orient_ne_zero {p q r : ℝ × ℝ} (hpq : p ≠ q) (hcol : ¬ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))) :
    orient p q r ≠ 0 := by
  intro h0
  apply hcol
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨q - p, fun x hx => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  unfold orient at h0
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · by_cases h1 : q.1 = p.1
    · have h2 : q.2 ≠ p.2 := fun h => hpq (Prod.ext h1.symm h.symm)
      have h2' : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr h2
      have hx1 : x.1 = p.1 := by
        have : (q.2 - p.2) * (x.1 - p.1) = 0 := by rw [h1] at h0; linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h h2'
        · linarith
      refine ⟨(x.2 - p.2) / (q.2 - p.2), Prod.ext ?_ ?_⟩
      · simp [h1, hx1]
      · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp; ring
    · have h1' : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr h1
      refine ⟨(x.1 - p.1) / (q.1 - p.1), Prod.ext ?_ ?_⟩
      · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        field_simp; ring
      · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp
        linear_combination h0

theorem general_of_det (P : Finset (ℝ × ℝ))
    (h : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0) :
    GeneralPosition (enum P) := by
  refine ⟨enum_injective P, fun i j l hij hjl hil => ?_⟩
  exact h _ (enum_mem P i) _ (enum_mem P j) _ (enum_mem P l)
    (fun e => hij (enum_injective P e)) (fun e => hil (enum_injective P e)) (fun e => hjl (enum_injective P e))

/-- The frozen halving count of the enumeration equals the number of unordered halving pairs. -/
theorem halving_eq (P : Finset (ℝ × ℝ)) (hev : Even P.card) :
    halvingCount (enum P) = ((P.powersetCard 2).filter (fun s => ∃ p q, s = {p, q} ∧ p ≠ q ∧
      (2 * (P.filter (fun r => 0 < orient p q r)).card + 2 = P.card ∧
       2 * (P.filter (fun r => orient p q r < 0)).card + 2 = P.card))).card := by
  classical
  by_cases hn : 2 ≤ P.card
  · rw [← pairs_card P (fun p q => 2 * (P.filter (fun r => 0 < orient p q r)).card + 2 = P.card ∧
        2 * (P.filter (fun r => orient p q r < 0)).card + 2 = P.card)
      (fun p q h => ⟨by rw [filter_swap_pos]; exact h.2, by rw [filter_swap_neg]; exact h.1⟩)]
    unfold halvingCount
    congr 1
    ext ij
    simp only [mem_filter, mem_univ, true_and]
    rw [frozen_cond P hev hn]
  · have hlt : P.card < 2 := by omega
    have hz : (P.powersetCard 2) = ∅ := powersetCard_eq_empty.mpr hlt
    rw [hz, filter_empty, card_empty]
    unfold halvingCount
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, j⟩ - ⟨hij, -⟩
    have := j.isLt; omega

/-- The halving condition of OpenAI's count, as a predicate on two points of `P`. -/
def HC (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  2 * (P.filter (fun r => 0 < orient p q r)).card + 2 = P.card ∧
    2 * (P.filter (fun r => orient p q r < 0)).card + 2 = P.card

theorem HC_symm (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) (h : HC P p q) : HC P q p :=
  ⟨by rw [filter_swap_pos]; exact h.2, by rw [filter_swap_neg]; exact h.1⟩

theorem frozen_bound (hF : type_of% @power_bounds) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (C : ℝ) (n₀ : ℕ), ∀ P : Finset (ℝ × ℝ), Even P.card → n₀ ≤ P.card →
      (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0) →
      (((P.powersetCard 2).filter (fun s => ∃ p q, s = {p, q} ∧ p ≠ q ∧ HC P p q)).card : ℝ) ≤
        C * (P.card : ℝ) ^ ((4 : ℝ) / 3 - ε) := by
  obtain ⟨ε, hε, C, n₀, H⟩ := hF.1
  refine ⟨ε, hε, C, n₀, fun P hev hn hdet => ?_⟩
  have := H P.card hev hn (enum P) (general_of_det P hdet)
  rw [halving_eq P hev] at this
  exact this

/-! ## Reader A -/

theorem closure_A (hF : type_of% @power_bounds) : type_of% @ReaderA.reading_thm_1_1 := by
  obtain ⟨ε, hε, C, n₀, H⟩ := frozen_bound hF
  refine ⟨ε, hε, C, n₀, fun P hev hn hcol => ?_⟩
  have hdet : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0 :=
    fun p hp q hq r hr hpq hpr hqr => orient_ne_zero hpq (hcol p hp q hq r hr hpq hpr hqr)
  refine le_of_eq_of_le ?_ (H P hev hn hdet)
  unfold ReaderA.h
  congr 2
  refine filter_congr (fun s hs => ?_)
  have hsub := (mem_powersetCard.mp hs).1
  constructor
  · rintro ⟨p, q, rfl, -, -, hne, h1, h2⟩
    exact ⟨p, q, rfl, hne, h1, h2⟩
  · rintro ⟨p, q, rfl, hne, h1, h2⟩
    exact ⟨p, q, rfl, hsub (mem_insert_self _ _), hsub (mem_insert_of_mem (mem_singleton_self _)), hne, h1, h2⟩

/-! ## Reader B -/

noncomputable def toPair (z : Sym2 (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  Sym2.lift ⟨fun a b => ({a, b} : Finset (ℝ × ℝ)), fun a b => pair_comm a b⟩ z

theorem sym2_card (P : Finset (ℝ × ℝ)) :
    (P.sym2.filter (fun z => ∃ p q, z = s(p, q) ∧ p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ HC P p q)).card =
      ((P.powersetCard 2).filter (fun s => ∃ p q, s = {p, q} ∧ p ≠ q ∧ HC P p q)).card := by
  refine Finset.card_bij (fun z _ => toPair z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨-, p, q, rfl, hp, hq, hne, hH⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne⟩, p, q, rfl, hne, hH⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [mem_singleton.mp hx]; exact hq
  · intro z₁ hz₁ z₂ hz₂ h
    obtain ⟨-, a, b, rfl, -⟩ := mem_filter.mp hz₁
    obtain ⟨-, c, d, rfl, -⟩ := mem_filter.mp hz₂
    have hS := congrArg (fun s : Finset (ℝ × ℝ) => (s : Set (ℝ × ℝ))) h
    simp only [toPair, Sym2.lift_mk, coe_insert, coe_singleton] at hS
    exact Sym2.eq_iff.mpr ((Set.pair_eq_pair_iff).mp hS)
  · intro t ht
    obtain ⟨htP, p, q, rfl, hne, hH⟩ := mem_filter.mp ht
    have hsub := (mem_powersetCard.mp htP).1
    have hp := hsub (mem_insert_self _ _)
    have hq := hsub (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨s(p, q), mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hp, hq⟩, p, q, rfl, hp, hq, hne, hH⟩, rfl⟩

theorem closure_B (hF : type_of% @power_bounds) : type_of% @ReaderB.readingTheorem1_1 := by
  obtain ⟨ε, hε, C, n₀, H⟩ := frozen_bound hF
  refine ⟨ε, hε, C, n₀, fun n hn hev P hP hcol => ?_⟩
  subst hP
  have hdet : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0 :=
    fun p hp q hq r hr hpq hpr hqr => orient_ne_zero hpq (hcol p hp q hq r hr hpq hpr hqr)
  refine le_of_eq_of_le ?_ (H P hev hn hdet)
  rw [← sym2_card]
  unfold ReaderB.h ReaderB.halvingPairs
  congr 2

/-! ## Reader C -/

theorem countC_left (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) :
    ReaderC.leftCount P p q = (P.filter (fun r => 0 < orient p q r)).card := by
  unfold ReaderC.leftCount
  congr 1
  refine filter_congr (fun r _ => ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩)
  · rintro rfl; unfold orient at h; nlinarith
  · rintro rfl; unfold orient at h; nlinarith

theorem countC_right (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) :
    ReaderC.rightCount P p q = (P.filter (fun r => orient p q r < 0)).card := by
  unfold ReaderC.rightCount
  congr 1
  refine filter_congr (fun r _ => ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩)
  · rintro rfl; unfold orient at h; nlinarith
  · rintro rfl; unfold orient at h; nlinarith

theorem closure_C (hF : type_of% @power_bounds) : type_of% @ReaderC.reading_O74_thm11 := by
  obtain ⟨ε, hε, C, n₀, H⟩ := frozen_bound hF
  refine ⟨ε, hε, C, n₀, fun n hn hev P hP hcol => ?_⟩
  subst hP
  refine le_of_eq_of_le ?_ (H P hev hn hcol)
  unfold ReaderC.halvingCount
  congr 2
  refine filter_congr (fun T hT => ?_)
  have hsub := (mem_powersetCard.mp hT).1
  have hcard := (mem_powersetCard.mp hT).2
  constructor
  · rintro ⟨p, hp, q, hq, hne, h1, h2⟩
    refine ⟨p, q, ?_, hne, by rw [← countC_left]; exact h1, by rw [← countC_right]; exact h2⟩
    symm
    refine eq_of_subset_of_card_le ?_ (by rw [hcard, card_pair hne])
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [mem_singleton.mp hx]; exact hq
  · rintro ⟨p, q, rfl, hne, h1, h2⟩
    exact ⟨p, mem_insert_self _ _, q, mem_insert_of_mem (mem_singleton_self _), hne,
      by rw [countC_left]; exact h1, by rw [countC_right]; exact h2⟩

end TargetO.Halving

#print axioms TargetO.Halving.closure_A
#print axioms TargetO.Halving.closure_B
#print axioms TargetO.Halving.closure_C
