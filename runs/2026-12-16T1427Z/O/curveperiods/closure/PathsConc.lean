import Mathlib
import Closure.CurvePathsBase

/-!
# Reversal and threefold concatenation of reader-B paths (O175 assembly, part 2)
-/

open MeasureTheory TargetO.CurveChen TargetO.CurveWords

namespace TargetO.CurvePaths

variable {N : ℕ}

/-! ## Helpers -/

lemma co_affine {ρ f : ℝ → Fin N → ℂ} {m k a b : ℝ} (h : ContinuousOn ρ (Set.Icc 0 1))
    (hmaps : Set.MapsTo (fun s => m * s - k) (Set.Icc a b) (Set.Icc 0 1))
    (hf : ∀ s ∈ Set.Icc a b, f s = ρ (m * s - k)) : ContinuousOn f (Set.Icc a b) :=
  (h.comp (by fun_prop : Continuous fun s : ℝ => m * s - k).continuousOn hmaps).congr hf

lemma cdo_affine {ρ f : ℝ → Fin N → ℂ} {m k a b a' b' : ℝ} (h : ContDiffOn ℝ 1 ρ (Set.Icc a' b'))
    (hmaps : Set.MapsTo (fun s => m * s - k) (Set.Icc a b) (Set.Icc a' b'))
    (hf : ∀ s ∈ Set.Icc a b, f s = ρ (m * s - k)) : ContDiffOn ℝ 1 f (Set.Icc a b) :=
  (h.comp (by fun_prop : ContDiff ℝ 1 fun s : ℝ => m * s - k).contDiffOn hmaps).congr hf

lemma third_piece {ρ f : ℝ → Fin N → ℂ} {P Q : Finset ℝ} (l : ℝ)
    (hP : ∀ a ∈ P, ∀ b ∈ P, a < b → (∀ c ∈ P, ¬ (a < c ∧ c < b)) → ContDiffOn ℝ 1 ρ (Set.Icc a b))
    (hPQ : ∀ c ∈ P, (c + l) / 3 ∈ Q)
    (hQP : ∀ x ∈ Q, l / 3 ≤ x → x ≤ (l + 1) / 3 → 3 * x - l ∈ P)
    (hf : ∀ s, l / 3 ≤ s → s ≤ (l + 1) / 3 → f s = ρ (3 * s - l))
    {a b : ℝ} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a < b) (hcons : ∀ c ∈ Q, ¬ (a < c ∧ c < b))
    (hla : l / 3 ≤ a) (hbl : b ≤ (l + 1) / 3) : ContDiffOn ℝ 1 f (Set.Icc a b) := by
  refine cdo_affine (m := 3) (k := l) (a' := 3 * a - l) (b' := 3 * b - l)
    (hP _ (hQP a ha hla (by linarith)) _ (hQP b hb (by linarith) hbl) (by linarith) ?_) ?_ ?_
  · rintro c hc ⟨h1, h2⟩
    exact hcons _ (hPQ c hc) ⟨by linarith, by linarith⟩
  · intro s hs
    simp only [Set.mem_Icc] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  · intro s hs
    exact hf s (by linarith [hs.1]) (by linarith [hs.2])

lemma pick {P : Finset ℝ} (h0 : (0 : ℝ) ∈ P) (h1 : (1 : ℝ) ∈ P) {y : ℝ}
    (hy : y = 0 ∨ y = 1 ∨ y ∈ P) : y ∈ P := by
  rcases hy with rfl | rfl | h <;> assumption

lemma ell_congr {ρ ρ' : ℝ → Fin N → ℂ} (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ρ x = ρ' x) (ω : Form N) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ell ρ ω x = ell ρ' ω x := by
  intro x hx
  have hev : ρ =ᶠ[nhds x] ρ' := Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) h
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  simp only [ell, Set.indicator_of_mem hx']
  rw [h x hx, hev.deriv_eq]

lemma J_congr {α : Type*} (ℓ ℓ' : α → ℝ → ℂ) (h : ∀ x, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ℓ x s = ℓ' x s) :
    ∀ (ws : List α), ∀ t ∈ Set.Icc (0 : ℝ) 1, J 0 (ws.map ℓ) t = J 0 (ws.map ℓ') t := by
  intro ws
  induction ws with
  | nil => intro t _; rfl
  | cons x l ih =>
    intro t ht
    simp only [List.map_cons, J_cons]
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
    have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    simp only [h x s hs', ih s (Set.Ioo_subset_Icc_self hs')]

lemma S_congr {ρ ρ' : ℝ → Fin N → ℂ} (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ρ x = ρ' x) :
    S (ell ρ) 0 1 = S (ell ρ') 0 1 := by
  funext ws
  exact J_congr _ _ (fun ω => ell_congr h ω) ws 1 ⟨zero_le_one, le_rfl⟩

/-- The reversed path. -/
noncomputable def rev (ρ : ℝ → Fin N → ℂ) : ℝ → Fin N → ℂ := fun s => ρ (1 - s)

theorem rev_path {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ) :
    ReaderCurveB.IsPiecewiseC1Path V (rev ρ) := by
  obtain ⟨P, h0, h1, hPI, hP⟩ := hρ.pieces
  refine ⟨co_affine (m := -1) (k := -1) hρ.cont ?_ ?_, ?_, ?_⟩
  · intro s hs
    simp only [Set.mem_Icc] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  · intro s _
    simp only [rev]
    congr 1
    ring
  · intro t ht
    exact hρ.mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · classical
    refine ⟨P.image (fun c => 1 - c), ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨1, h1, by norm_num⟩
    · exact Finset.mem_image.2 ⟨0, h0, by norm_num⟩
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      have := hPI d hd
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · intro a ha b hb hab hcons
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      refine cdo_affine (m := -1) (k := -1) (a' := b') (b' := a')
        (hP b' hb' a' ha' (by linarith) ?_) ?_ ?_
      · rintro c hc ⟨h1c, h2c⟩
        exact hcons (1 - c) (Finset.mem_image.2 ⟨c, hc, rfl⟩) ⟨by linarith, by linarith⟩
      · intro s hs
        simp only [Set.mem_Icc] at hs ⊢
        constructor <;> linarith [hs.1, hs.2]
      · intro s _
        simp only [rev]
        congr 1
        ring

/-- `ρ₁` then `ρ₂` then `ρ₃`, each run over a third of `[0,1]`. -/
noncomputable def conc3 (ρ₁ ρ₂ ρ₃ : ℝ → Fin N → ℂ) : ℝ → Fin N → ℂ := fun s =>
  if s ≤ 1 / 3 then ρ₁ (3 * s) else if s ≤ 2 / 3 then ρ₂ (3 * s - 1) else ρ₃ (3 * s - 2)

theorem conc3_path {V : Set (Fin N → ℂ)} {ρ₁ ρ₂ ρ₃ : ℝ → Fin N → ℂ}
    (h1 : ReaderCurveB.IsPiecewiseC1Path V ρ₁) (h2 : ReaderCurveB.IsPiecewiseC1Path V ρ₂)
    (h3 : ReaderCurveB.IsPiecewiseC1Path V ρ₃) (h12 : ρ₁ 1 = ρ₂ 0) (h23 : ρ₂ 1 = ρ₃ 0) :
    ReaderCurveB.IsPiecewiseC1Path V (conc3 ρ₁ ρ₂ ρ₃) := by
  classical
  obtain ⟨P1, h01, h11, hPI1, hP1⟩ := h1.pieces
  obtain ⟨P2, h02, h12', hPI2, hP2⟩ := h2.pieces
  obtain ⟨P3, h03, h13, hPI3, hP3⟩ := h3.pieces
  have hf1 : ∀ s, (0 : ℝ) / 3 ≤ s → s ≤ (0 + 1) / 3 → conc3 ρ₁ ρ₂ ρ₃ s = ρ₁ (3 * s - 0) := by
    intro s hs1 hs2
    simp only [conc3]
    rw [if_pos (by linarith)]
    congr 1
    ring
  have hf2 : ∀ s, (1 : ℝ) / 3 ≤ s → s ≤ (1 + 1) / 3 → conc3 ρ₁ ρ₂ ρ₃ s = ρ₂ (3 * s - 1) := by
    intro s hs1 hs2
    simp only [conc3]
    split_ifs with h
    · have : s = 1 / 3 := by linarith
      subst this
      rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num, h12]
      congr 1
      norm_num
    · rfl
    · exfalso; linarith
  have hf3 : ∀ s, (2 : ℝ) / 3 ≤ s → s ≤ (2 + 1) / 3 → conc3 ρ₁ ρ₂ ρ₃ s = ρ₃ (3 * s - 2) := by
    intro s hs1 hs2
    simp only [conc3]
    split_ifs with h h'
    · exfalso; linarith
    · have : s = 2 / 3 := by linarith
      subst this
      rw [show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num, h23]
      congr 1
      norm_num
    · rfl
  have mapsTo3 : ∀ l : ℝ, Set.MapsTo (fun s => 3 * s - l) (Set.Icc (l / 3) ((l + 1) / 3))
      (Set.Icc 0 1) := by
    intro l s hs
    simp only [Set.mem_Icc] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨?_, ?_, ?_⟩
  · have c1 := co_affine h1.cont (mapsTo3 0) (fun s hs => hf1 s hs.1 hs.2)
    have c2 := co_affine h2.cont (mapsTo3 1) (fun s hs => hf2 s hs.1 hs.2)
    have c3 := co_affine h3.cont (mapsTo3 2) (fun s hs => hf3 s hs.1 hs.2)
    have e : Set.Icc (0 : ℝ) 1 = (Set.Icc ((0 : ℝ) / 3) ((0 + 1) / 3) ∪
        Set.Icc ((1 : ℝ) / 3) ((1 + 1) / 3)) ∪ Set.Icc ((2 : ℝ) / 3) ((2 + 1) / 3) := by
      rw [show ((0 : ℝ) / 3) = 0 by norm_num, show ((0 : ℝ) + 1) / 3 = 1 / 3 by norm_num,
        show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num, show ((2 : ℝ) + 1) / 3 = 1 by norm_num,
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [e]
    exact (c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc).union_of_isClosed c3
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    simp only [conc3]
    split_ifs with h h'
    · exact h1.mem _ ⟨by linarith, by linarith⟩
    · exact h2.mem _ ⟨by linarith, by linarith⟩
    · exact h3.mem _ ⟨by linarith, by linarith⟩
  · obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℝ, Q = (P1.image (fun c => (c + 0) / 3) ∪
        P2.image (fun c => (c + 1) / 3)) ∪ P3.image (fun c => (c + 2) / 3) := ⟨_, rfl⟩
    have hbnd : ∀ c, c ∈ P1 ∨ c ∈ P2 ∨ c ∈ P3 → 0 ≤ c ∧ c ≤ 1 := by
      rintro c (hc | hc | hc)
      · exact hPI1 c hc
      · exact hPI2 c hc
      · exact hPI3 c hc
    have hPQ1 : ∀ c ∈ P1, (c + 0) / 3 ∈ Q := fun c hc => by
      rw [hQ]; simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl ⟨c, hc, rfl⟩)
    have hPQ2 : ∀ c ∈ P2, (c + 1) / 3 ∈ Q := fun c hc => by
      rw [hQ]; simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
    have hPQ3 : ∀ c ∈ P3, (c + 2) / 3 ∈ Q := fun c hc => by
      rw [hQ]; simp only [Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨c, hc, rfl⟩
    have hQcases : ∀ x ∈ Q, (∃ c ∈ P1, (c + 0) / 3 = x) ∨ (∃ c ∈ P2, (c + 1) / 3 = x) ∨
        (∃ c ∈ P3, (c + 2) / 3 = x) := by
      intro x hx
      rw [hQ] at hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      exact or_assoc.mp hx
    have hQP : ∀ (l : ℝ) (Pl : Finset ℝ), 0 ∈ Pl → 1 ∈ Pl →
        (l = 0 ∧ Pl = P1 ∨ l = 1 ∧ Pl = P2 ∨ l = 2 ∧ Pl = P3) →
        ∀ x ∈ Q, l / 3 ≤ x → x ≤ (l + 1) / 3 → 3 * x - l ∈ Pl := by
      intro l Pl h0l h1l hl x hx hlx hxl
      refine pick h0l h1l ?_
      rcases hQcases x hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;>
      · obtain ⟨hc0, hc1⟩ := hbnd c (by tauto)
        rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first
          | (exfalso; linarith)
          | (left; linarith)
          | (right; left; linarith)
          | (right; right; convert hc using 1 <;> linarith)
    have hQI : ∀ x ∈ Q, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      rcases hQcases x hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;>
      · obtain ⟨hc0, hc1⟩ := hbnd c (by tauto)
        constructor <;> linarith
    have m13 : (1 : ℝ) / 3 ∈ Q := by
      have := hPQ2 0 h02; norm_num at this; exact this
    have m23 : (2 : ℝ) / 3 ∈ Q := by
      have := hPQ3 0 h03; norm_num at this; exact this
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · have := hPQ1 0 h01; norm_num at this; exact this
    · have := hPQ3 1 h13; norm_num at this; exact this
    · intro c hc
      exact hQI c hc
    · intro a ha b hb hab hcons
      have ha0 := hQI a ha
      have hb0 := hQI b hb
      by_cases hb1 : b ≤ 1 / 3
      · exact third_piece 0 hP1 hPQ1 (hQP 0 P1 h01 h11 (Or.inl ⟨rfl, rfl⟩)) hf1 ha hb hab hcons
          (by linarith) (by linarith)
      · have ha1 : 1 / 3 ≤ a := by
          by_contra hne
          exact hcons _ m13 ⟨by linarith, by linarith⟩
        by_cases hb2 : b ≤ 2 / 3
        · exact third_piece 1 hP2 hPQ2 (hQP 1 P2 h02 h12' (Or.inr (Or.inl ⟨rfl, rfl⟩))) hf2
            ha hb hab hcons (by linarith) (by linarith)
        · have ha2 : 2 / 3 ≤ a := by
            by_contra hne
            exact hcons _ m23 ⟨by linarith, by linarith⟩
          exact third_piece 2 hP3 hPQ3 (hQP 2 P3 h03 h13 (Or.inr (Or.inr ⟨rfl, rfl⟩))) hf3
            ha hb hab hcons (by linarith) (by linarith)

theorem S_conc3 {V : Set (Fin N → ℂ)} {ρ₁ ρ₂ ρ₃ : ℝ → Fin N → ℂ}
    (h1 : ReaderCurveB.IsPiecewiseC1Path V ρ₁) (h2 : ReaderCurveB.IsPiecewiseC1Path V ρ₂)
    (h3 : ReaderCurveB.IsPiecewiseC1Path V ρ₃) (h12 : ρ₁ 1 = ρ₂ 0) (h23 : ρ₂ 1 = ρ₃ 0) :
    S (ell (conc3 ρ₁ ρ₂ ρ₃)) 0 1 =
      conv (S (ell ρ₃) 0 1) (conv (S (ell ρ₂) 0 1) (S (ell ρ₁) 0 1)) := by
  have hc := conc3_path h1 h2 h3 h12 h23
  have hl : ∀ x u v, IntervalIntegrable (ell (conc3 ρ₁ ρ₂ ρ₃) x) volume u v :=
    fun x u v => ell_ii hc x u v
  rw [S_chen _ hl 0 (2 / 3) 1, S_chen _ hl 0 (1 / 3) (2 / 3),
    ← S_restr hc (a := 0) (b := 1 / 3) le_rfl (by norm_num) (by norm_num),
    ← S_restr hc (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num),
    ← S_restr hc (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) le_rfl]
  have hA : ∀ x ∈ Set.Ioo (0 : ℝ) 1, restr (conc3 ρ₁ ρ₂ ρ₃) (2 / 3) 1 x = ρ₃ x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    simp only [restr, conc3]
    rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr (by linarith))]
    congr 1
    ring
  have hB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, restr (conc3 ρ₁ ρ₂ ρ₃) (1 / 3) (2 / 3) x = ρ₂ x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    simp only [restr, conc3]
    rw [if_neg (not_le.mpr (by linarith)), if_pos (by linarith)]
    congr 1
    ring
  have hC : ∀ x ∈ Set.Ioo (0 : ℝ) 1, restr (conc3 ρ₁ ρ₂ ρ₃) 0 (1 / 3) x = ρ₁ x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    simp only [restr, conc3]
    rw [if_pos (by linarith)]
    congr 1
    ring
  rw [S_congr hA, S_congr hB, S_congr hC]

/-- A path followed by its reverse cancels. -/
theorem S_rev_cancel {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ) :
    conv (S (ell (rev ρ)) 0 1) (S (ell ρ) 0 1) = one := by
  have hc1 : ReaderCurveB.IsPiecewiseC1Path V (const (ρ 1)) :=
    const_path (hρ.mem 1 ⟨zero_le_one, le_rfl⟩)
  have hr := rev_path hρ
  have h23 : const (ρ 1) 1 = rev ρ 0 := by simp [const, rev]
  have hσ := conc3_path hρ hc1 hr rfl h23
  have key := S_conc3 hρ hc1 hr rfl h23
  rw [S_const, one_conv] at key
  rw [← key]
  have hsym : ∀ s, conc3 ρ (const (ρ 1)) (rev ρ) (1 - s) = conc3 ρ (const (ρ 1)) (rev ρ) s := by
    intro s
    simp only [conc3, const, rev]
    split_ifs <;> first
      | rfl
      | (exfalso; linarith)
      | (congr 1; linarith)
  have hl : ∀ x u v, IntervalIntegrable (ell (conc3 ρ (const (ρ 1)) (rev ρ)) x) volume u v :=
    fun x u v => ell_ii hσ x u v
  have := S_reflect _ hl 0 (1 / 2) ?_
  · rwa [show (2 : ℝ) * (1 / 2) - 0 = 1 by norm_num] at this
  · intro ω s
    rw [show (2 : ℝ) * (1 / 2) - s = 1 - s by ring]
    have hd : deriv (conc3 ρ (const (ρ 1)) (rev ρ)) (1 - s) =
        - deriv (conc3 ρ (const (ρ 1)) (rev ρ)) s := by
      have h := deriv_comp_const_sub (f := conc3 ρ (const (ρ 1)) (rev ρ)) (a := 1) (x := s)
      have e : (fun x => conc3 ρ (const (ρ 1)) (rev ρ) (1 - x)) = conc3 ρ (const (ρ 1)) (rev ρ) :=
        funext hsym
      rw [e] at h
      rw [h, neg_neg]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [ell, Set.indicator_of_mem hs', Set.indicator_of_mem hs]
      rw [hd, hsym]
      simp [ReaderCurveB.formEval, Finset.sum_neg_distrib]
    · have hs' : 1 - s ∉ Set.Icc (0 : ℝ) 1 := fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp only [ell, Set.indicator_of_notMem hs', Set.indicator_of_notMem hs, neg_zero]

end TargetO.CurvePaths

