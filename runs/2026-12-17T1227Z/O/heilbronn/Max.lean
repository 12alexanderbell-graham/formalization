import Readings.heilbronn
import Closure.Heilbronn
import ComparatorChallenges.HeilbronnTriangle

/-! # Target O, family O94 (scope document 191): the maximum defining Δ(n) exists (run 2026-12-17T1227Z).

Run 2026-12-02T0628Z left three claims of the Heilbronn readers open because "the maximum defining Δ(n) exists" was
not proved: reader A's `reading_Delta_max_exists`, reader B's `reading_delta_exists`, and reader B's refutation of the
almost-`n^{-2}` formulation (`reading_almost_false`), whose `Δ(n)` is a relation (`IsGreatest`), so it says nothing
about sizes where no maximum exists. Here:

* **Compactness.** For `n ≥ 3`, `g f = min` over triples of distinct indices of `area (f i) (f j) (f k)` is continuous
  on `([0,1]²)ⁿ`, a compact set, so it has a maximiser `f*`. For injective `f`, `g f` is `Δ(P)` of the image of `f`
  (distinct indices ↔ distinct points), and every `P ⊆ [0,1]²` with `|P| = n` is such an image (enumerate `P`). If
  `f*` is injective, `g f*` is the greatest `Δ(P)`. If not, two indices share a point, the triangle through them and a
  third index has area 0, so every `Δ(P)` is `≤ 0`, hence `= 0` (areas are `≥ 0`), and any `P` (n points on a
  segment) gives the greatest value.
* **Closed:** `max_exists_A` (reader A's statement, `IsGreatest (deltaValues n) (Delta n)`), `delta_exists_B`
  (reader B's), `almost_false_B` (reader B's "the almost `n^{-2}` formulation is false", from the frozen
  `almost_n_minus_two_refuted`), and `almost_fails_at_half_B` (reader B's "fails at `ε = η/2`" from the constants of
  Theorem 1.1 given as hypotheses, as reader B states it; the deduction of run 0628Z plus existence).
* **Still not closable:** every reader's Theorem 1.1 for every `n ≥ n₀` (the frozen statement gives an unbounded
  sequence of sizes; scope document 191 discloses this), and reader A's statements that bundle it. -/

open OAI.Problem355 Filter

namespace TargetO.HeilbronnMax

/-- Ordered triples of pairwise distinct indices. -/
def idxTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

theorem idxTriples_nonempty {n : ℕ} (hn : 3 ≤ n) : (idxTriples n).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [idxTriples, Fin.ext_iff]⟩

/-- The smallest triangle of an indexed family of `n` points (over distinct indices). -/
noncomputable def g {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ × ℝ) : ℝ :=
  (idxTriples n).inf' (idxTriples_nonempty hn) (fun t => ReaderA.area (f t.1) (f t.2.1) (f t.2.2))

theorem area_nonneg (p q r : ℝ × ℝ) : 0 ≤ ReaderA.area p q r := by
  unfold ReaderA.area; positivity

theorem area_self (p r : ℝ × ℝ) : ReaderA.area p p r = 0 := by
  unfold ReaderA.area; simp

theorem g_continuous {n : ℕ} (hn : 3 ≤ n) : Continuous (g hn) := by
  have hfun : g hn = (idxTriples n).inf' (idxTriples_nonempty hn)
      (fun t (a : Fin n → ℝ × ℝ) => ReaderA.area (a t.1) (a t.2.1) (a t.2.2)) := by
    funext a; simp only [g, Finset.inf'_apply]
  rw [hfun]
  refine Continuous.finset_inf' _ fun _ _ => ?_
  unfold ReaderA.area
  fun_prop

theorem DeltaP_nonneg (P : Finset (ℝ × ℝ)) (h : 3 ≤ P.card) : 0 ≤ ReaderA.DeltaP P h :=
  Finset.le_inf' _ _ fun t _ => area_nonneg _ _ _

theorem DeltaP_congr {P Q : Finset (ℝ × ℝ)} (hPQ : P = Q) (h : 3 ≤ P.card) (h' : 3 ≤ Q.card) :
    ReaderA.DeltaP P h = ReaderA.DeltaP Q h' := by
  subst hPQ; rfl

theorem card_image {n : ℕ} {f : Fin n → ℝ × ℝ} (hf : Function.Injective f) :
    (Finset.univ.image f).card = n := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- For an injective family, `Δ` of its image is `g`. -/
theorem DeltaP_image {n : ℕ} (hn : 3 ≤ n) {f : Fin n → ℝ × ℝ} (hf : Function.Injective f)
    (h : 3 ≤ (Finset.univ.image f).card) : ReaderA.DeltaP (Finset.univ.image f) h = g hn f := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun t ht => ?_
    have ht' := (Finset.mem_filter.1 ht).2
    have hmem : (f t.1, f t.2.1, f t.2.2) ∈ ReaderA.distinctTriples (Finset.univ.image f) := by
      simp only [ReaderA.distinctTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨⟨⟨t.1, rfl⟩, ⟨t.2.1, rfl⟩, ⟨t.2.2, rfl⟩⟩, hf.ne ht'.1, hf.ne ht'.2.1, hf.ne ht'.2.2⟩
    unfold ReaderA.DeltaP
    exact Finset.inf'_le (fun s : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => ReaderA.area s.1 s.2.1 s.2.2) hmem
  · refine Finset.le_inf' _ _ fun s hs => ?_
    simp only [ReaderA.distinctTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, true_and] at hs
    obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩, h1, h2, h3⟩ := hs
    have hmem : (i, j, k) ∈ idxTriples n := by
      simp only [idxTriples, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact h1 (hi.symm.trans hj)
      · rintro rfl; exact h2 (hi.symm.trans hk)
      · rintro rfl; exact h3 (hj.symm.trans hk)
    have := Finset.inf'_le (fun t : Fin n × Fin n × Fin n => ReaderA.area (f t.1) (f t.2.1) (f t.2.2)) hmem
    simp only at this
    rw [hi, hj, hk] at this
    exact this

/-- The compact set of families of `n` points of the unit square. -/
def K (n : ℕ) : Set (Fin n → ℝ × ℝ) := Set.univ.pi (fun _ => ReaderA.unitSquare)

theorem K_compact (n : ℕ) : IsCompact (K n) :=
  isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc

/-- Every value `Δ(P)` is `g` of an injective family in `K`. -/
theorem value_eq_g {n : ℕ} (hn : 3 ≤ n) {d : ℝ} (hd : d ∈ ReaderA.deltaValues n) :
    ∃ f ∈ K n, Function.Injective f ∧ d = g hn f := by
  obtain ⟨P, h, hsq, hP, rfl⟩ := hd
  let e := P.equivFinOfCardEq hP
  let f : Fin n → ℝ × ℝ := fun i => (e.symm i : ℝ × ℝ)
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have himg : Finset.univ.image f = P := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [f]⟩
  refine ⟨f, fun i _ => hsq (e.symm i).2, hf, ?_⟩
  rw [DeltaP_congr himg.symm h (by rw [card_image hf]; exact hn), DeltaP_image hn hf]

/-- `n` distinct points on the bottom edge. -/
theorem exists_value {n : ℕ} (hn : 3 ≤ n) : ∃ d, d ∈ ReaderA.deltaValues n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let f : Fin n → ℝ × ℝ := fun i => ((i : ℝ) / n, 0)
  have hf : Function.Injective f := by
    intro i j hij
    have h1 : ((i : ℕ) : ℝ) / n = ((j : ℕ) : ℝ) / n := congrArg Prod.fst hij
    rw [div_left_inj' hn0.ne'] at h1
    exact Fin.ext (by exact_mod_cast h1)
  have hc : 3 ≤ (Finset.univ.image f).card := by rw [card_image hf]; exact hn
  refine ⟨_, Finset.univ.image f, hc, ?_, card_image hf, rfl⟩
  intro x hx
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
  obtain ⟨i, rfl⟩ := hx
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hn0.le, (div_le_one hn0).2 ?_⟩, ⟨le_rfl, zero_le_one⟩⟩
  exact_mod_cast i.2.le

/-- The maximum defining `Δ(n)` exists, for every `n ≥ 3`. -/
theorem exists_greatest {n : ℕ} (hn : 3 ≤ n) : ∃ m, IsGreatest (ReaderA.deltaValues n) m := by
  have hne : (K n).Nonempty := ⟨fun _ => (0, 0), fun _ _ => ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨fs, hfs, hmax⟩ := (K_compact n).exists_isMaxOn hne (g_continuous hn).continuousOn
  have hle : ∀ d ∈ ReaderA.deltaValues n, d ≤ g hn fs := by
    intro d hd
    obtain ⟨f, hfK, -, rfl⟩ := value_eq_g hn hd
    exact hmax hfK
  by_cases hinj : Function.Injective fs
  · have hc : 3 ≤ (Finset.univ.image fs).card := by rw [card_image hinj]; exact hn
    refine ⟨g hn fs, ⟨Finset.univ.image fs, hc, ?_, card_image hinj, (DeltaP_image hn hinj hc).symm⟩, hle⟩
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hfs i (Set.mem_univ _)
  · -- two indices share a point: `g fs = 0`, so every value is `0`
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne'⟩ := hinj
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun k _ => by
        by_cases h : k = i
        · simp [h]
        · simp [hcon k h]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := this.trans Finset.card_le_two
      omega
    have hmem : (i, j, k) ∈ idxTriples n := by
      simp only [idxTriples, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne', hki.symm, hkj.symm⟩
    have hg0 : g hn fs ≤ 0 := by
      have := Finset.inf'_le (fun t : Fin n × Fin n × Fin n => ReaderA.area (fs t.1) (fs t.2.1) (fs t.2.2)) hmem
      simp only at this
      rw [hij, area_self] at this
      exact this
    obtain ⟨d0, hd0⟩ := exists_value hn
    refine ⟨d0, hd0, fun d hd => ?_⟩
    obtain ⟨P, h, -, -, rfl⟩ := hd0
    exact (hle d hd).trans (hg0.trans (DeltaP_nonneg P h))

/-- **Reader A's `reading_Delta_max_exists`, closed.** -/
theorem max_exists_A : type_of% @ReaderA.reading_Delta_max_exists := by
  intro n hn
  obtain ⟨m, hm⟩ := exists_greatest hn
  unfold ReaderA.Delta
  rw [hm.csSup_eq]
  exact hm

/-! ## Reader B -/

theorem isLeast_B (P : Finset (ℝ × ℝ)) (h : 3 ≤ P.card) :
    IsLeast (ReaderB.triangleAreas P) (ReaderA.DeltaP P h) := by
  constructor
  · obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' (ReaderA.distinctTriples_nonempty h)
      (fun t => ReaderA.area t.1 t.2.1 t.2.2)
    simp only [ReaderA.distinctTriples, Finset.mem_filter, Finset.mem_product] at ht
    exact ⟨t.1, ht.1.1, t.2.1, ht.1.2.1, t.2.2, ht.1.2.2, ht.2.1, ht.2.2.1, ht.2.2.2, heq⟩
  · rintro a ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, rfl⟩
    have hmem : (p, q, r) ∈ ReaderA.distinctTriples P := by
      simp only [ReaderA.distinctTriples, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp, hq, hr⟩, hpq, hpr, hqr⟩
    show (ReaderA.distinctTriples P).inf' _ (fun t => ReaderA.area t.1 t.2.1 t.2.2) ≤ ReaderA.area p q r
    exact Finset.inf'_le (fun t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => ReaderA.area t.1 t.2.1 t.2.2) hmem

/-- Reader B's set of values of `Δ(P)` is reader A's, for `n ≥ 3`. -/
theorem set_B_eq {n : ℕ} (hn : 3 ≤ n) :
    {x : ℝ | ∃ P : Finset (ℝ × ℝ), (↑P : Set (ℝ × ℝ)) ⊆ ReaderB.unitSquare ∧ P.card = n ∧
      ReaderB.IsDeltaSet P x} = ReaderA.deltaValues n := by
  ext x
  constructor
  · rintro ⟨P, hsq, hP, hx⟩
    have h : 3 ≤ P.card := hP ▸ hn
    exact ⟨P, h, hsq, hP, hx.unique (isLeast_B P h)⟩
  · rintro ⟨P, h, hsq, hP, rfl⟩
    exact ⟨P, hsq, hP, isLeast_B P h⟩

theorem isDeltaNum_Delta {n : ℕ} (hn : 3 ≤ n) : ReaderB.IsDeltaNum n (ReaderA.Delta n) := by
  unfold ReaderB.IsDeltaNum
  rw [set_B_eq hn]
  exact max_exists_A n hn

/-- **Reader B's `reading_delta_exists`, closed.** -/
theorem delta_exists_B : type_of% @ReaderB.reading_delta_exists :=
  fun n hn => ⟨_, isDeltaNum_Delta hn⟩

/-- Reader B's bound at `ε` gives reader A's (`Δ(n)` is reader B's greatest value). -/
theorem A_of_B (ε : ℝ)
    (h : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℝ, ReaderB.IsDeltaNum n d →
      d ≤ C * (n : ℝ) ^ ((-2 : ℝ) + ε)) : ReaderA.AlmostBoundAt ε := by
  obtain ⟨C, n₀, hC⟩ := h
  exact ⟨C, n₀, fun n h3 hn => hC n hn _ (isDeltaNum_Delta h3)⟩

/-- **Reader B's `reading_almost_false`, closed from the frozen `almost_n_minus_two_refuted`.** -/
theorem almost_false_B (hF : type_of% @almost_n_minus_two_refuted) :
    type_of% @ReaderB.reading_almost_false := by
  intro hB
  exact hF.2 (TargetO.Heilbronn.frozen_of_A _ (A_of_B _ (hB _ hF.1)))

/-- **Reader B's `reading_almost_fails_at_half`, closed** (its hypotheses are Theorem 1.1's conclusion with the
constants given, as reader B states it; the `d` it quantifies over now exists). -/
theorem almost_fails_at_half_B : type_of% @ReaderB.reading_almost_fails_at_half := by
  rintro η c₁ hη hc n₀ h3 h ⟨C, n₁, hC⟩
  obtain ⟨n, hn⟩ := (eventually_atTop.1 ((TargetO.Heilbronn.eventually_big η c₁ C hη hc).and
    ((eventually_ge_atTop (max n₀ n₁)).and (eventually_ge_atTop 1)))).imp fun N hN => hN N le_rfl
  obtain ⟨hbig, hmax, h1⟩ := hn
  have hn3 : 3 ≤ n := le_trans h3 (le_trans (le_max_left _ _) hmax)
  have hlo := h n (le_trans (le_max_left _ _) hmax) _ (isDeltaNum_Delta hn3)
  have hhi := hC n (le_trans (le_max_right _ _) hmax) _ (isDeltaNum_Delta hn3)
  rw [TargetO.Heilbronn.split n h1 η] at hlo
  have hpos : 0 < (n : ℝ) ^ (-2 + η / 2) := Real.rpow_pos_of_pos (by exact_mod_cast h1) _
  have : c₁ * (n : ℝ) ^ (η / 2) ≤ C := by
    have := hlo.trans hhi
    nlinarith
  linarith

end TargetO.HeilbronnMax

#print axioms TargetO.HeilbronnMax.max_exists_A
#print axioms TargetO.HeilbronnMax.delta_exists_B
#print axioms TargetO.HeilbronnMax.almost_false_B
#print axioms TargetO.HeilbronnMax.almost_fails_at_half_B
