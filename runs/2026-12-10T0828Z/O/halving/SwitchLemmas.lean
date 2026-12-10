import Closure.Halving

/-! # Target O, family O74: helpers for the closures of the readers' Theorem 1.2 (run 2026-12-10T0828Z).

The readers define a switch by the sweep: the marked set (points with fewer than `k` points of strictly smaller
`y - s x`) differs just before and just after a determined slope `σ`. OpenAI's `switchCount P k` counts index pairs
`i < j` with `0 < k < n` and exactly `k - 1` points strictly below the line through `P i`, `P j` at its slope.

`core`: if `s₁ < σ = slope p q < s₂` and every other determined slope lies outside `[s₁, s₂]`, a change of the marked
set between `s₁` and `s₂` forces `0 < k < |P|` and exactly `k - 1` points strictly below `p` at slope `σ` (only the
pair `p, q` changes order in `y - s x` across `σ`). `frozen_mem` turns that into a member of OpenAI's switch set;
`iso` isolates a determined slope from the others; `generic_frozen` gives OpenAI's `Generic` for the enumeration of a
finite set from a normalized genericity hypothesis. -/

open OAI.PlanarHalving Finset

namespace TargetO.HalvingSwitch

open TargetO.Halving

/-- The marked set at slope `s` and rank `k` (the readers' definition). -/
noncomputable def mk (P : Finset (ℝ × ℝ)) (k : ℕ) (s : ℝ) : Finset (ℝ × ℝ) :=
  P.filter (fun p => (P.filter (fun q => q.2 - s * q.1 < p.2 - s * p.1)).card < k)

/-- The number of points of `P` strictly below `p` in `y - s x`. -/
noncomputable def rk (P : Finset (ℝ × ℝ)) (s : ℝ) (p : ℝ × ℝ) : ℕ :=
  (P.filter (fun q => q.2 - s * q.1 < p.2 - s * p.1)).card

theorem slope_symm (p q : ℝ × ℝ) : slope q p = slope p q := by
  unfold OAI.PlanarHalving.slope
  rw [← neg_sub q.2 p.2, ← neg_sub q.1 p.1, neg_div_neg_eq]

theorem val_eq {p q : ℝ × ℝ} (h : p.1 ≠ q.1) : p.2 - slope p q * p.1 = q.2 - slope p q * q.1 := by
  have h' : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold OAI.PlanarHalving.slope
  field_simp
  ring

theorem lt_iff_pos {a b : ℝ × ℝ} (s : ℝ) (hd : 0 < b.1 - a.1) :
    (a.2 - s * a.1 < b.2 - s * b.1 ↔ s < slope a b) := by
  unfold OAI.PlanarHalving.slope
  rw [lt_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

theorem lt_iff_neg {a b : ℝ × ℝ} (s : ℝ) (hd : b.1 - a.1 < 0) :
    (a.2 - s * a.1 < b.2 - s * b.1 ↔ slope a b < s) := by
  unfold OAI.PlanarHalving.slope
  rw [div_lt_iff_of_neg hd]
  constructor <;> intro h <;> nlinarith

/-- The order of two points in `y - s x` does not change on `[s₁, s₂]` when their slope lies outside. -/
theorem stable {a b : ℝ × ℝ} (hab : a.1 ≠ b.1) {s₁ s₂ s : ℝ} (hs1 : s₁ ≤ s) (hs2 : s ≤ s₂)
    (h : slope a b < s₁ ∨ s₂ < slope a b) :
    (a.2 - s * a.1 < b.2 - s * b.1 ↔ a.2 - s₁ * a.1 < b.2 - s₁ * b.1) := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hab)) with hd | hd
  · rw [lt_iff_neg s hd, lt_iff_neg s₁ hd]
    rcases h with h | h
    · exact ⟨fun _ => h, fun _ => lt_of_lt_of_le h hs1⟩
    · constructor <;> intro h' <;> linarith
  · rw [lt_iff_pos s hd, lt_iff_pos s₁ hd]
    rcases h with h | h
    · constructor <;> intro h' <;> linarith
    · exact ⟨fun _ => lt_of_le_of_lt (hs1.trans hs2) h, fun _ => lt_of_le_of_lt hs2 h⟩

/-- Splitting off one point of the count. -/
theorem rk_split (P : Finset (ℝ × ℝ)) (s : ℝ) (u v : ℝ × ℝ) (hv : v ∈ P) :
    rk P s u = ((P.erase v).filter (fun l => l.2 - s * l.1 < u.2 - s * u.1)).card +
      (if v.2 - s * v.1 < u.2 - s * u.1 then 1 else 0) := by
  unfold rk
  rw [card_filter, card_filter, ← add_sum_erase P _ hv, add_comm]

/-- One endpoint of the swapping pair. -/
theorem half (P : Finset (ℝ × ℝ)) (k : ℕ) {u v : ℝ × ℝ} (hu : u ∈ P) (hv : v ∈ P) (huv : u.1 ≠ v.1)
    {s₁ s₂ : ℝ} (h1 : s₁ < slope u v) (h2 : slope u v < s₂)
    (hst : ∀ l ∈ P, l ≠ v → ∀ s, s₁ ≤ s → s ≤ s₂ →
      (l.2 - s * l.1 < u.2 - s * u.1 ↔ l.2 - s₁ * l.1 < u.2 - s₁ * u.1))
    (hxor : ¬ (rk P s₁ u < k ↔ rk P s₂ u < k)) :
    0 < k ∧ k < P.card ∧ rk P (slope u v) u = k - 1 := by
  obtain ⟨B, hB⟩ : ∃ B, ((P.erase v).filter (fun l => l.2 - s₁ * l.1 < u.2 - s₁ * u.1)).card = B := ⟨_, rfl⟩
  have hE : ∀ s, s₁ ≤ s → s ≤ s₂ →
      ((P.erase v).filter (fun l => l.2 - s * l.1 < u.2 - s * u.1)).card = B := by
    intro s hs1 hs2
    rw [← hB]
    congr 1
    exact filter_congr (fun l hl => hst l (mem_of_mem_erase hl) (ne_of_mem_erase hl) s hs1 hs2)
  have ht := rk_split P (slope u v) u v hv
  have hr1 := rk_split P s₁ u v hv
  have hr2 := rk_split P s₂ u v hv
  rw [hE _ h1.le h2.le] at ht
  rw [hE _ le_rfl (h1.trans h2).le] at hr1
  rw [hE _ (h1.trans h2).le le_rfl] at hr2
  have hvu : ¬ (v.2 - slope u v * v.1 < u.2 - slope u v * u.1) := by
    rw [val_eq huv]; exact lt_irrefl _
  rw [if_neg hvu, add_zero] at ht
  have huv' : u ≠ v := fun h => huv (by rw [h])
  -- B + 2 ≤ |P|: neither `u` nor `v` is counted
  have hBle : B + 2 ≤ P.card := by
    have hsub : (P.erase v).filter (fun l => l.2 - s₁ * l.1 < u.2 - s₁ * u.1) ⊆ (P.erase v).erase u := by
      intro l hl
      obtain ⟨hl1, hl2⟩ := mem_filter.mp hl
      refine mem_erase.mpr ⟨?_, hl1⟩
      intro hlu; rw [hlu] at hl2; exact lt_irrefl _ hl2
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv', hu⟩), card_erase_of_mem hv, hB] at hc
    have h2P : 2 ≤ P.card := by
      have := card_le_card (show ({u, v} : Finset (ℝ × ℝ)) ⊆ P from by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact hu
        · rw [mem_singleton.mp hx]; exact hv)
      rw [card_pair huv'] at this; exact this
    omega
  -- across the slope of `u v`, exactly the comparison of `v` with `u` flips
  have hflip : (v.2 - s₁ * v.1 < u.2 - s₁ * u.1) ↔ ¬ (v.2 - s₂ * v.1 < u.2 - s₂ * u.1) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr huv) with hd | hd
    · rw [lt_iff_neg s₁ hd, lt_iff_neg s₂ hd, slope_symm]
      constructor
      · intro h; linarith
      · intro h; exact absurd h2 h
    · rw [lt_iff_pos s₁ hd, lt_iff_pos s₂ hd, slope_symm]
      constructor
      · intro _ h; linarith
      · intro _; exact h1
  refine ⟨?_, ?_, ?_⟩ <;>
  · by_cases hc : v.2 - s₁ * v.1 < u.2 - s₁ * u.1
    · have hc2 := hflip.mp hc
      rw [if_pos hc] at hr1; rw [if_neg hc2] at hr2
      rw [hr1, hr2] at hxor; omega
    · have hc2 : v.2 - s₂ * v.1 < u.2 - s₂ * u.1 := by
        by_contra h; exact hc (hflip.mpr h)
      rw [if_neg hc] at hr1; rw [if_pos hc2] at hr2
      rw [hr1, hr2] at hxor; omega

/-- The marked set changes across an isolated determined slope only at OpenAI's switch condition. -/
theorem core (P : Finset (ℝ × ℝ)) (k : ℕ) {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P) (hpq : p.1 ≠ q.1)
    (hx : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1)
    {s₁ s₂ : ℝ} (h1 : s₁ < slope p q) (h2 : slope p q < s₂)
    (hiso : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (a = p ∧ b = q) → ¬ (a = q ∧ b = p) →
      slope a b < s₁ ∨ s₂ < slope a b)
    (hne : mk P k s₁ ≠ mk P k s₂) :
    0 < k ∧ k < P.card ∧ rk P (slope p q) p = k - 1 ∧ rk P (slope p q) q = k - 1 := by
  have hst : ∀ a ∈ P, ∀ b ∈ P, ¬ (a = p ∧ b = q) → ¬ (a = q ∧ b = p) → ∀ s, s₁ ≤ s → s ≤ s₂ →
      (a.2 - s * a.1 < b.2 - s * b.1 ↔ a.2 - s₁ * a.1 < b.2 - s₁ * b.1) := by
    intro a ha b hb n1 n2 s hs1 hs2
    by_cases hab : a = b
    · subst hab; simp
    · exact stable (hx a ha b hb hab) hs1 hs2 (hiso a ha b hb hab n1 n2)
  have hpq' : p ≠ q := fun h => hpq (by rw [h])
  have hrk : rk P (slope p q) q = rk P (slope p q) p := by
    unfold rk; rw [val_eq hpq]
  obtain ⟨r, hr, hxor⟩ : ∃ r ∈ P, ¬ (rk P s₁ r < k ↔ rk P s₂ r < k) := by
    by_contra hcon
    push_neg at hcon
    exact hne (filter_congr (fun r hr => hcon r hr))
  by_cases hrp : r = p
  · rw [hrp] at hxor
    obtain ⟨a, b, c⟩ := half P k hp hq hpq h1 h2
      (fun l hl hlq s hs1 hs2 => hst l hl p hp (fun h => hpq' h.2) (fun h => hlq h.1) s hs1 hs2) hxor
    exact ⟨a, b, c, hrk.trans c⟩
  · by_cases hrq : r = q
    · rw [hrq] at hxor
      have h1' : s₁ < slope q p := by rw [slope_symm]; exact h1
      have h2' : slope q p < s₂ := by rw [slope_symm]; exact h2
      obtain ⟨a, b, c⟩ := half P k hq hp (Ne.symm hpq) h1' h2'
        (fun l hl hlp s hs1 hs2 => hst l hl q hq (fun h => hlp h.1) (fun h => hpq' h.2.symm) s hs1 hs2) hxor
      rw [slope_symm] at c
      exact ⟨a, b, hrk.symm.trans c, c⟩
    · exfalso
      apply hxor
      have : rk P s₂ r = rk P s₁ r := by
        unfold rk; congr 1
        exact filter_congr (fun l hl => hst l hl r hr (fun h => hrq h.2) (fun h => hrp h.2) s₂
          (h1.trans h2).le le_rfl)
      rw [this]

/-! ## OpenAI's switch set -/

/-- OpenAI's switch set for the enumeration of `P`. -/
noncomputable def SW (P : Finset (ℝ × ℝ)) (k : ℕ) : Finset (Fin P.card × Fin P.card) :=
  univ.filter fun ij : Fin P.card × Fin P.card =>
    ij.1 < ij.2 ∧ 0 < k ∧ k < P.card ∧ belowCount (enum P) ij.1 ij.2 = k - 1

theorem switchCount_eq (P : Finset (ℝ × ℝ)) (k : ℕ) : switchCount (enum P) k = (SW P k).card := rfl

theorem belowCount_eq (P : Finset (ℝ × ℝ)) (i j : Fin P.card) :
    belowCount (enum P) i j = rk P (slope (enum P i) (enum P j)) (enum P i) := by
  unfold belowCount rk
  exact count_enum P (fun r => r.2 - slope (enum P i) (enum P j) * r.1 <
    (enum P i).2 - slope (enum P i) (enum P j) * (enum P i).1)

/-- A switching pair of points is an ordered index pair of OpenAI's switch set. -/
theorem frozen_mem (P : Finset (ℝ × ℝ)) (k : ℕ) {p q : ℝ × ℝ} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hk0 : 0 < k) (hkn : k < P.card) (hrp : rk P (slope p q) p = k - 1) (hrq : rk P (slope p q) q = k - 1) :
    ∃ ij ∈ SW P k, (enum P ij.1 = p ∧ enum P ij.2 = q) ∨ (enum P ij.1 = q ∧ enum P ij.2 = p) := by
  obtain ⟨i, ei⟩ : ∃ i, enum P i = p := ⟨_, enum_surj P hp⟩
  obtain ⟨j, ej⟩ : ∃ j, enum P j = q := ⟨_, enum_surj P hq⟩
  have hij : i ≠ j := fun h => hpq (by rw [← ei, ← ej, h])
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨(i, j), ?_, Or.inl ⟨ei, ej⟩⟩
    simp only [SW, mem_filter, mem_univ, true_and]
    refine ⟨h, hk0, hkn, ?_⟩
    rw [belowCount_eq, ei, ej]; exact hrp
  · refine ⟨(j, i), ?_, Or.inr ⟨ej, ei⟩⟩
    simp only [SW, mem_filter, mem_univ, true_and]
    refine ⟨h, hk0, hkn, ?_⟩
    rw [belowCount_eq, ei, ej, slope_symm]; exact hrq

/-! ## Isolation of a determined slope -/

theorem iso (P : Finset (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hsl : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → c ≠ d → slope a b = slope c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    ∃ η > 0, ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (a = p ∧ b = q) → ¬ (a = q ∧ b = p) →
      slope a b ≤ slope p q - η ∨ slope p q + η ≤ slope a b := by
  classical
  let D : Finset ℝ := ((P ×ˢ P).filter (fun ab : (ℝ × ℝ) × (ℝ × ℝ) =>
    ab.1 ≠ ab.2 ∧ ¬ (ab.1 = p ∧ ab.2 = q) ∧ ¬ (ab.1 = q ∧ ab.2 = p))).image (fun ab => slope ab.1 ab.2)
  have ht : slope p q ∉ D := by
    intro h
    obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.mp h
    obtain ⟨hab1, hne, n1, n2⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab1
    rcases hsl a ha b hb p hp q hq hne hpq he with h | h
    · exact n1 h
    · exact n2 h
  have hc : IsClosed (D : Set ℝ) := D.finite_toSet.isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl (slope p q) ht
  refine ⟨ε, hε, fun a ha b hb hab n1 n2 => ?_⟩
  have hd : slope a b ∈ D :=
    mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab, n1, n2⟩, rfl⟩
  have hnb : slope a b ∉ Metric.ball (slope p q) ε := fun h => hball h hd
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hnb
  by_contra hcon
  push_neg at hcon
  exact hnb ⟨by linarith [hcon.1], by linarith [hcon.2]⟩

/-- A slope close to, but different from, an isolated determined slope is not determined. -/
theorem not_det (P : Finset (ℝ × ℝ)) (hx : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) {p q : ℝ × ℝ} {η : ℝ}
    (hiso : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (a = p ∧ b = q) → ¬ (a = q ∧ b = p) →
      slope a b ≤ slope p q - η ∨ slope p q + η ≤ slope a b)
    {s : ℝ} (hs : s ≠ slope p q) (hs1 : slope p q - η < s) (hs2 : s < slope p q + η) :
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → b.2 - a.2 ≠ s * (b.1 - a.1) := by
  intro a ha b hb hab h
  have hd : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hx a ha b hb hab))
  have hsl : slope a b = s := by
    unfold OAI.PlanarHalving.slope; rw [h, mul_div_cancel_right₀ _ hd]
  by_cases n1 : a = p ∧ b = q
  · rw [n1.1, n1.2] at hsl; exact hs hsl.symm
  by_cases n2 : a = q ∧ b = p
  · rw [n2.1, n2.2, slope_symm] at hsl; exact hs hsl.symm
  rcases hiso a ha b hb hab n1 n2 with h' | h' <;> linarith

/-! ## Genericity -/

/-- A normalized form of the readers' genericity hypotheses. -/
def Norm (P : Finset (ℝ × ℝ)) : Prop :=
  (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0) ∧
  (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) ∧
  (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, a ≠ b → c ≠ d → slope a b = slope c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
  (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, ∀ e ∈ P, ∀ f ∈ P, a ≠ b → c ≠ d → e ≠ f →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → ¬ ((e = a ∧ f = b) ∨ (e = b ∧ f = a)) →
      ¬ ((e = c ∧ f = d) ∨ (e = d ∧ f = c)) →
      ∀ z, z ∈ openSegment ℝ a b → z ∈ openSegment ℝ c d → z ∉ segment ℝ e f)

theorem generic_frozen (P : Finset (ℝ × ℝ)) (hn : Norm P) : Generic (enum P) := by
  obtain ⟨hcol, hx, hsl, hseg⟩ := hn
  have hne : ∀ i j : Fin P.card, i ≠ j → enum P i ≠ enum P j := fun i j h e => h (enum_injective P e)
  have hpair : ∀ i j a b : Fin P.card, i < j → a < b → (i, j) ≠ (a, b) →
      ¬ ((enum P i = enum P a ∧ enum P j = enum P b) ∨ (enum P i = enum P b ∧ enum P j = enum P a)) := by
    rintro i j a b hij hab hne' (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hne' (Prod.ext (enum_injective P h1) (enum_injective P h2))
    · have e1 := enum_injective P h1
      have e2 := enum_injective P h2
      subst e1; subst e2; exact lt_asymm hij hab
  refine ⟨general_of_det P hcol, fun i j hij => hx _ (enum_mem P i) _ (enum_mem P j) (hne i j hij), ?_, ?_⟩
  · intro i j a b hij hab he
    rcases hsl _ (enum_mem P i) _ (enum_mem P j) _ (enum_mem P a) _ (enum_mem P b) (hne i j hij.ne)
      (hne a b hab.ne) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨enum_injective P h1, enum_injective P h2⟩
    · have e1 := enum_injective P h1
      have e2 := enum_injective P h2
      subst e1; subst e2; exact absurd hab (lt_asymm hij)
  · intro i j a b c d hij hab hcd h1 h2 h3 z hz1 hz2
    exact hseg _ (enum_mem P i) _ (enum_mem P j) _ (enum_mem P a) _ (enum_mem P b) _ (enum_mem P c)
      _ (enum_mem P d) (hne i j hij.ne) (hne a b hab.ne) (hne c d hcd.ne) (hpair i j a b hij hab h1)
      (hpair c d i j hcd hij h2) (hpair c d a b hcd hab h3) z hz1 hz2

theorem cross_of_slope {a b c d : ℝ × ℝ} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1) (h : slope a b = slope c d) :
    (b.2 - a.2) * (d.1 - c.1) = (d.2 - c.2) * (b.1 - a.1) := by
  unfold OAI.PlanarHalving.slope at h
  rwa [div_eq_div_iff (sub_ne_zero.mpr (Ne.symm hab)) (sub_ne_zero.mpr (Ne.symm hcd))] at h

theorem fpair {a b c d : ℝ × ℝ} (h : ({a, b} : Finset (ℝ × ℝ)) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h' := congrArg (fun s : Finset (ℝ × ℝ) => (s : Set (ℝ × ℝ))) h
  simp only [coe_insert, coe_singleton] at h'
  exact Set.pair_eq_pair_iff.mp h'

end TargetO.HalvingSwitch
