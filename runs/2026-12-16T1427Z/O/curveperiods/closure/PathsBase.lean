import Mathlib
import Readings.CurveB
import Closure.CurveChen
import Closure.CurveWords

/-!
# Letters of reader-B paths, restriction to a subinterval, constant paths (O175 assembly, part 1)

`ell ρ ω` is the letter of the path `ρ` for the ambient form `ω`, truncated to `[0,1]` (so it is integrable on every
interval); `S (ell ρ) a b` (from `Closure.CurveWords`) is the word series of `ρ` between times `a` and `b`.
-/

open MeasureTheory TargetO.CurveChen TargetO.CurveWords

namespace TargetO.CurvePaths

variable {N : ℕ}

/-- Ambient one-forms `∑ ωⱼ dxⱼ` (reader B's `IsAlgForm` is a predicate on these). -/
abbrev Form (N : ℕ) := Fin N → MvPolynomial (Fin N) ℂ

/-- The letter of `ρ` for `ω`, truncated to `[0,1]`. -/
noncomputable def ell (ρ : ℝ → Fin N → ℂ) (ω : Form N) : ℝ → ℂ :=
  Set.indicator (Set.Icc 0 1) (fun s => ReaderCurveB.formEval ω (ρ s) (deriv ρ s))

/-! ## Helper lemmas -/

lemma ell_of_mem (ρ : ℝ → Fin N → ℂ) (ω : Form N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ell ρ ω s = ReaderCurveB.formEval ω (ρ s) (deriv ρ s) := by
  simp only [ell, Set.indicator_of_mem hs]

lemma formEval_smul (ω : Form N) (z v : Fin N → ℂ) (r : ℝ) :
    ReaderCurveB.formEval ω z (r • v) = (r : ℂ) * ReaderCurveB.formEval ω z v := by
  simp only [ReaderCurveB.formEval, Finset.mul_sum, Pi.smul_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma continuousOn_formEval {ρ d : ℝ → Fin N → ℂ} (ω : Form N) {s : Set ℝ}
    (hd : ContinuousOn d s) (h : ContinuousOn ρ s) :
    ContinuousOn (fun s => ReaderCurveB.formEval ω (ρ s) (d s)) s := by
  unfold ReaderCurveB.formEval
  refine continuousOn_finset_sum _ fun j _ => ?_
  refine ContinuousOn.mul ?_ ?_
  · exact (MvPolynomial.continuous_eval (ω j)).comp_continuousOn h
  · exact (continuous_apply j).comp_continuousOn hd

lemma integrableOn_gap {ρ : ℝ → Fin N → ℂ} (ω : Form N) {a b : ℝ} (hab : a < b)
    (h : ContDiffOn ℝ 1 ρ (Set.Icc a b)) :
    IntegrableOn (fun s => ReaderCurveB.formEval ω (ρ s) (deriv ρ s)) (Set.Icc a b) := by
  have hc : ContinuousOn
      (fun s => ReaderCurveB.formEval ω (ρ s) (derivWithin ρ (Set.Icc a b) s)) (Set.Icc a b) :=
    continuousOn_formEval ω (h.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
      h.continuousOn
  have hi := (hc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  refine hi.congr_fun (fun s hs => ?_) measurableSet_Ioo
  show ReaderCurveB.formEval ω (ρ s) (derivWithin ρ (Set.Icc a b) s) = _
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

lemma sorted_pieces (P : Finset ℝ) (h0 : (0 : ℝ) ∈ P) (h1 : (1 : ℝ) ∈ P)
    (hP : ∀ c ∈ P, c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (k : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t k = 1 ∧ ∀ i, i < k → t i < t (i + 1) ∧ t i ∈ P ∧
      t (i + 1) ∈ P ∧ ∀ c ∈ P, ¬ (t i < c ∧ c < t (i + 1)) := by
  classical
  have hcard : 0 < P.card := Finset.card_pos.mpr ⟨0, h0⟩
  set e := P.orderEmbOfFin rfl
  refine ⟨P.card - 1, fun i => if h : i < P.card then e ⟨i, h⟩ else 1, ?_, ?_, ?_⟩
  · simp only [dif_pos hcard]
    rw [Finset.orderEmbOfFin_zero rfl hcard]
    exact le_antisymm (Finset.min'_le _ _ h0) (Finset.le_min' _ _ _ fun c hc => (hP c hc).1)
  · simp only [dif_pos (Nat.sub_lt hcard (Nat.succ_pos 0))]
    rw [Finset.orderEmbOfFin_last rfl hcard]
    exact le_antisymm (Finset.max'_le _ _ _ fun c hc => (hP c hc).2) (Finset.le_max' _ _ h1)
  · intro i hi
    have hi1 : i < P.card := by omega
    have hi2 : i + 1 < P.card := by omega
    simp only [dif_pos hi1, dif_pos hi2]
    refine ⟨e.strictMono (by simp [Fin.lt_def]), Finset.orderEmbOfFin_mem _ _ _,
      Finset.orderEmbOfFin_mem _ _ _, ?_⟩
    rintro c hc ⟨hlt1, hlt2⟩
    have : c ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨j, rfl⟩ := this
    have a1 := e.lt_iff_lt.mp hlt1
    have a2 := e.lt_iff_lt.mp hlt2
    simp only [Fin.lt_def] at a1 a2
    omega

lemma integrableOn_letter {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ}
    (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ) (ω : Form N) :
    IntegrableOn (fun s => ReaderCurveB.formEval ω (ρ s) (deriv ρ s)) (Set.Icc 0 1) := by
  obtain ⟨P, hP0, hP1, hPI, hPc⟩ := hρ.pieces
  obtain ⟨k, t, ht0, htk, ht⟩ := sorted_pieces P hP0 hP1 hPI
  have h := IntervalIntegrable.trans_iterate (μ := volume) (a := t) (n := k)
    (f := fun s => ReaderCurveB.formEval ω (ρ s) (deriv ρ s)) (fun i hi => by
      obtain ⟨hlt, hti, hti1, hnone⟩ := ht i hi
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2
        (integrableOn_gap ω hlt (hPc _ hti _ hti1 hlt hnone)))
  rw [ht0, htk] at h
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 h

lemma iterInt_eq_J {ρ : ℝ → Fin N → ℂ} (ws : List (Form N)) : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ReaderCurveB.iterInt ρ ws t = J 0 (ws.map (ell ρ)) t := by
  induction ws with
  | nil => intro t _; rfl
  | cons ω ws ih =>
    intro t ht
    rw [ReaderCurveB.iterInt, List.map_cons, J_cons]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht.1] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [ell_of_mem ρ ω hs', ih s hs', mul_comm]

lemma J_map_congr {α : Type*} (ws : List α) (f g : α → ℝ → ℂ)
    (h : ∀ x ∈ ws, ∀ s ∈ Set.Icc (0 : ℝ) 1, f x s = g x s) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, J 0 (ws.map f) t = J 0 (ws.map g) t := by
  induction ws with
  | nil => intro t _; rfl
  | cons x ws ih =>
    intro t ht
    rw [List.map_cons, List.map_cons, J_cons, J_cons]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht.1] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [h x List.mem_cons_self s hs', ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) s hs']

lemma gap_sub (P : Finset ℝ) (h0 : (0 : ℝ) ∈ P) (h1 : (1 : ℝ) ∈ P) {c d : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hn : ∀ x ∈ P, ¬ (c < x ∧ x < d)) (hcd : c < d) :
    ∃ p ∈ P, ∃ q ∈ P, p < q ∧ (∀ x ∈ P, ¬ (p < x ∧ x < q)) ∧ Set.Icc c d ⊆ Set.Icc p q := by
  classical
  have hne1 : (P.filter (· ≤ c)).Nonempty := ⟨0, by simp [h0, hc.1]⟩
  have hne2 : (P.filter (d ≤ ·)).Nonempty := ⟨1, by simp [h1, hd.2]⟩
  have ha : (P.filter (· ≤ c)).max' hne1 ∈ P ∧ (P.filter (· ≤ c)).max' hne1 ≤ c := by
    simpa using (P.filter (· ≤ c)).max'_mem hne1
  have hb : (P.filter (d ≤ ·)).min' hne2 ∈ P ∧ d ≤ (P.filter (d ≤ ·)).min' hne2 := by
    simpa using (P.filter (d ≤ ·)).min'_mem hne2
  refine ⟨_, ha.1, _, hb.1, by linarith [ha.2, hb.2], ?_, Set.Icc_subset_Icc ha.2 hb.2⟩
  rintro x hx ⟨hpx, hxq⟩
  by_cases h1' : x ≤ c
  · exact absurd (Finset.le_max' _ x (by simp [hx, h1'])) (not_le.mpr hpx)
  by_cases h2' : d ≤ x
  · exact absurd (Finset.min'_le _ x (by simp [hx, h2'])) (not_le.mpr hxq)
  exact hn x hx ⟨not_le.mp h1', not_le.mp h2'⟩

theorem ell_ii {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ)
    (ω : Form N) (u v : ℝ) : IntervalIntegrable (ell ρ ω) volume u v := by
  have : Integrable (ell ρ ω) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_letter hρ ω)
  exact this.intervalIntegrable

theorem iterInt_eq_S {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ)
    (ws : List (Form N)) : ReaderCurveB.iterInt ρ ws 1 = S (ell ρ) 0 1 ws :=
  iterInt_eq_J ws 1 ⟨zero_le_one, le_rfl⟩

/-- The path `ρ` on `[a,b]`, run over `[0,1]`. -/
noncomputable def restr (ρ : ℝ → Fin N → ℂ) (a b : ℝ) : ℝ → Fin N → ℂ := fun s => ρ (a + (b - a) * s)

lemma deriv_restr (ρ : ℝ → Fin N → ℂ) (a b s : ℝ) :
    deriv (restr ρ a b) s = (b - a) • deriv ρ (a + (b - a) * s) := by
  have h1 := deriv_comp_mul_left (b - a) (fun y => ρ (a + y)) s
  rw [deriv_comp_const_add] at h1
  exact h1

theorem restr_path {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ReaderCurveB.IsPiecewiseC1Path V (restr ρ a b) := by
  classical
  obtain ⟨P, hP0, hP1, hPI, hPc⟩ := hρ.pieces
  have hba : 0 < b - a := sub_pos.2 hab
  have hmap : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (b - a) * s ∈ Set.Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have haff : ContDiff ℝ 1 (fun s : ℝ => a + (b - a) * s) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact hρ.cont.comp haff.continuous.continuousOn hmap
  · intro s hs; exact hρ.mem _ (hmap s hs)
  · let f : ℝ → ℝ := fun x => (x - a) / (b - a)
    refine ⟨(insert 0 (insert 1 (P.image f))).filter (· ∈ Set.Icc (0 : ℝ) 1), ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro c hc; exact (Finset.mem_filter.1 hc).2
    · intro c hc d hd hcd hnone
      have hc' := (Finset.mem_filter.1 hc).2
      have hd' := (Finset.mem_filter.1 hd).2
      have hnP : ∀ x ∈ P, ¬ (a + (b - a) * c < x ∧ x < a + (b - a) * d) := by
        rintro x hx ⟨hx1, hx2⟩
        have e1 : c < f x := by
          show c < (x - a) / (b - a)
          rw [lt_div_iff₀ hba]; linarith
        have e2 : f x < d := by
          show (x - a) / (b - a) < d
          rw [div_lt_iff₀ hba]; linarith
        refine hnone (f x) (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx)), ?_, ?_⟩) ⟨e1, e2⟩
        · linarith [hc'.1]
        · linarith [hd'.2]
      obtain ⟨p, hp, q, hq, hpq, hpqn, hsub⟩ :=
        gap_sub P hP0 hP1 (hmap c hc') (hmap d hd') hnP (by nlinarith)
      exact ((hPc p hp q hq hpq hpqn).mono hsub).comp haff.contDiffOn
        (fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)

theorem S_restr {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    S (ell (restr ρ a b)) 0 1 = S (ell ρ) a b := by
  funext w
  show J 0 (w.map (ell (restr ρ a b))) 1 = J a (w.map (ell ρ)) b
  rw [← J_affine a b, reparam, List.map_map]
  refine J_map_congr w _ _ (fun ω _ s hs => ?_) 1 ⟨zero_le_one, le_rfl⟩
  have hu : a + (b - a) * s ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  simp only [Function.comp_apply, ell_of_mem _ _ hs, ell_of_mem _ _ hu]
  rw [deriv_restr, formEval_smul]
  rfl

/-- The constant path. -/
def const (x : Fin N → ℂ) : ℝ → Fin N → ℂ := fun _ => x

theorem const_path {V : Set (Fin N → ℂ)} {x : Fin N → ℂ} (hx : x ∈ V) :
    ReaderCurveB.IsPiecewiseC1Path V (const x) := by
  refine ⟨continuousOn_const, fun _ _ => hx, {0, 1}, by simp, by simp, ?_,
    fun _ _ _ _ _ _ => contDiffOn_const⟩
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> simp

theorem S_const (x : Fin N → ℂ) : S (ell (const x)) 0 1 = one := by
  funext w
  cases w with
  | nil => simp [S]
  | cons ω l =>
    have h : ell (const x) ω = fun _ => 0 := by
      funext s
      have hd : deriv (const x) s = 0 := by
        show deriv (fun _ => x) s = 0
        exact deriv_const s x
      simp [ell, ReaderCurveB.formEval, hd]
    simp [S, J_cons, h]

end TargetO.CurvePaths
