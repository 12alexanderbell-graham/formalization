import Mathlib
import Readings.CurveB
import ComparatorChallenges.CurvePeriodSubspace
import Closure.CurveSingleChartBSub
import Closure.CurveLocal
import Closure.CurveCover
import Closure.CurveWords
import Closure.CurvePathsConc

/-!
# Reader B's field of curve periods lies in the frozen `curvePeriodField` (copy of AssemblyB.lean against the CurvePeriodSubspace challenge)

Cut the path into pieces each inside one chart (Lebesgue number), make a detour from each cut point to a nearby
algebraic point of the curve and back (`exists_alg_path`), and telescope: the word series of the path equals the
ordered product of the series of the pieces `δᵢ⁻¹ · γᵢ · δᵢ₊₁`, each of which has algebraic endpoints and lies in one
chart, so its iterated integrals are frozen curve periods (`period_mem_of_chart`).
-/

open MeasureTheory TargetO.CurveChen TargetO.CurveWords TargetO.CurvePaths

namespace TargetO.CurveAssemblyBSub

local notation "Fz" => OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField

variable {N : ℕ}

/-- Words all of whose letters are algebraic forms. -/
def Good (w : List (Form N)) : Prop := ∀ ω ∈ w, ReaderCurveB.IsAlgForm ω

lemma one_mem_Fz (w : List (Form N)) : (one : List (Form N) → ℂ) w ∈ Fz := by
  unfold one; split_ifs
  · exact one_mem _
  · exact zero_mem _

lemma conv_mem_good (x y : List (Form N) → ℂ) (hx : ∀ w, Good w → x w ∈ Fz)
    (hy : ∀ w, Good w → y w ∈ Fz) : ∀ w, Good w → conv x y w ∈ Fz := by
  intro w hw
  unfold conv
  refine sum_mem fun k _ => mul_mem (hx _ fun ω h => hw ω (List.mem_of_mem_take h))
    (hy _ fun ω h => hw ω (List.mem_of_mem_drop h))

lemma prodL_mem_good (x : ℕ → List (Form N) → ℂ) (k : ℕ)
    (hx : ∀ i, i < k → ∀ w, Good w → x i w ∈ Fz) : ∀ j, j ≤ k → ∀ w, Good w → prodL x j w ∈ Fz := by
  intro j
  induction j with
  | zero => intro _ w _; exact one_mem_Fz w
  | succ j ih =>
    intro hj
    rw [prodL_succ]
    exact conv_mem_good _ _ (hx j (by omega)) (ih (by omega))

lemma path_inter {V W : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ReaderCurveB.IsPiecewiseC1Path V ρ)
    (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1, ρ s ∈ W) : ReaderCurveB.IsPiecewiseC1Path (V ∩ W) ρ :=
  ⟨hρ.cont, fun s hs => ⟨hρ.mem s hs, hW s hs⟩, hρ.pieces⟩

lemma path_of_contDiffOn {V : Set (Fin N → ℂ)} {ρ : ℝ → Fin N → ℂ} (hρ : ContDiffOn ℝ 1 ρ (Set.Icc 0 1))
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) 1, ρ s ∈ V) : ReaderCurveB.IsPiecewiseC1Path V ρ := by
  classical
  refine ⟨hρ.continuousOn, hV, ⟨{0, 1}, by simp, by simp, ?_, ?_⟩⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp
  · intro a ha b hb hab _
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · exact hρ
    · exact absurd hab (by norm_num)
    · exact absurd hab (lt_irrefl _)

/-- Chart data, packaged. -/
abbrev ChartT (N m : ℕ) := Σ n : ℕ, (Fin N ≃ Fin n ⊕ Unit) × (Fin n → Fin m)

noncomputable def mf {m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ) (κ : ChartT N m) (y : Fin N → ℂ) : ℂ :=
  TargetO.CurveLocal.minorAt f κ.2.1 κ.2.2 y

lemma isOpen_mf {m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ) (κ : ChartT N m) :
    IsOpen {y | mf f κ y ≠ 0} :=
  isOpen_ne_fun (TargetO.CurveLocal.continuous_minorAt f κ.2.1 κ.2.2) continuous_const

theorem period_mem {m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hf : ReaderCurveB.IsSmoothAffineCurveEqs f)
    (γ : ℝ → Fin N → ℂ) (hγ : ReaderCurveB.IsPiecewiseC1Path (ReaderCurveB.zeroSet f) γ)
    (h0 : ∀ j, IsAlgebraic ℚ (γ 0 j)) (h1 : ∀ j, IsAlgebraic ℚ (γ 1 j))
    (ws : List (Form N)) (hws : ∀ ω ∈ ws, ReaderCurveB.IsAlgForm ω) :
    ReaderCurveB.iterInt γ ws 1 ∈ Fz := by
  classical
  set V := ReaderCurveB.zeroSet f with hVdef
  have hγ0 : γ 0 ∈ V := hγ.mem 0 ⟨le_rfl, zero_le_one⟩
  -- `N ≥ 1`: the curve has a point other than `γ 0`
  have hN : 1 ≤ N := by
    by_contra hN
    have hN0 : N = 0 := by omega
    subst hN0
    have hacc := ((hf.2 (γ 0) hγ0).2)
    rw [accPt_iff_nhds] at hacc
    obtain ⟨y, -, hy⟩ := hacc Set.univ Filter.univ_mem
    exact hy (Subsingleton.elim _ _)
  -- a chart at every point of the curve
  have hκ : ∀ x ∈ V, ∃ κ : ChartT N m, mf f κ x ≠ 0 := by
    intro x hx
    obtain ⟨n, σ, e, h⟩ := TargetO.CurveCover.exists_minor (ReaderCurveB.jacobian f x) hN
      (hf.2 x hx).1
    exact ⟨⟨n, σ, e⟩, h⟩
  let κ : (Fin N → ℂ) → ChartT N m := fun x =>
    if h : x ∈ V then Classical.choose (hκ x h) else Classical.choose (hκ (γ 0) hγ0)
  have hκx : ∀ x ∈ V, mf f (κ x) x ≠ 0 := fun x hx => by
    simp only [κ, dif_pos hx]; exact Classical.choose_spec (hκ x hx)
  let U : (Fin N → ℂ) → Set (Fin N → ℂ) := fun x => {y | mf f (κ x) y ≠ 0}
  obtain ⟨k, t, ht0, htk, htmono, hcov⟩ := TargetO.CurveCover.exists_partition γ hγ.cont U
    (fun x => isOpen_mf f (κ x)) (fun s hs => hκx _ (hγ.mem s hs))
  choose! sp hsp hspU using hcov
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [ht0] at htk; exact absurd htk (by norm_num)
    · exact h
  have hmono : ∀ i j, i ≤ j → j ≤ k → t i ≤ t j := by
    intro i j hij hjk
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (htmono j (by omega)).le
  have htI : ∀ i, i ≤ k → t i ∈ Set.Icc (0 : ℝ) 1 := fun i hi =>
    ⟨ht0 ▸ hmono 0 i (Nat.zero_le _) hi, htk ▸ hmono i k hi le_rfl⟩
  -- the chart of piece `i`
  let K : ℕ → ChartT N m := fun i => κ (γ (sp i))
  have hpiece : ∀ i, i < k → ∀ u ∈ Set.Icc (t i) (t (i + 1)), mf f (K i) (γ u) ≠ 0 :=
    fun i hi u hu => hspU i hi u hu
  have hIcc_i : ∀ i, i < k → t i ∈ Set.Icc (t i) (t (i + 1)) := fun i hi => ⟨le_rfl, (htmono i hi).le⟩
  have hIcc_i1 : ∀ i, 0 < i → i ≤ k → t i ∈ Set.Icc (t (i - 1)) (t (i - 1 + 1)) := fun i h0 hi => by
    have e : i - 1 + 1 = i := by omega
    rw [e]; exact ⟨(htmono (i - 1) (by omega)).le.trans_eq (by rw [e]), le_rfl⟩
  -- detours at the cut points
  have hδ : ∀ i, ∃ δ : ℝ → Fin N → ℂ, i ≤ k →
      ReaderCurveB.IsPiecewiseC1Path V δ ∧ δ 0 = γ (t i) ∧ (∀ j, IsAlgebraic ℚ (δ 1 j)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (0 < i → mf f (K (i - 1)) (δ s) ≠ 0) ∧ (i < k → mf f (K i) (δ s) ≠ 0)) ∧
      ((i = 0 ∨ k ≤ i) → ∃ x, δ = const x) := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨const (γ 0), fun _ => ⟨const_path hγ0, by simp [const, ht0], by simpa [const] using h0, ?_,
        fun _ => ⟨_, rfl⟩⟩⟩
      intro s _
      refine ⟨fun h => absurd h (lt_irrefl 0), fun hk' => ?_⟩
      have := hpiece 0 hk' (t 0) (hIcc_i 0 hk')
      simpa [const, ht0] using this
    by_cases hik : k ≤ i
    · refine ⟨const (γ 1), fun hi => ?_⟩
      have hik' : i = k := le_antisymm hi hik
      subst hik'
      refine ⟨const_path (hγ.mem 1 ⟨zero_le_one, le_rfl⟩), by simp [const, htk],
        by simpa [const] using h1, ?_, fun _ => ⟨_, rfl⟩⟩
      intro s _
      refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩
      have := hpiece (i - 1) (by omega) (t i) (hIcc_i1 i (by omega) le_rfl)
      simpa [const, htk] using this
    · rw [not_le] at hik
      have hpV : γ (t i) ∈ V := hγ.mem _ (htI i hik.le)
      have hA : γ (t i) ∈ {y | mf f (K (i - 1)) y ≠ 0} :=
        hpiece (i - 1) (by omega) (t i) (hIcc_i1 i (by omega) hik.le)
      have hB : γ (t i) ∈ {y | mf f (K i) y ≠ 0} := hpiece i hik (t i) (hIcc_i i hik)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((isOpen_mf f (K (i - 1))).inter (isOpen_mf f (K i)))
        _ ⟨hA, hB⟩
      obtain ⟨δ, hδc, hδ0, hδ1, hδm⟩ := TargetO.CurveLocal.exists_alg_path f hf (K i).2.1 (K i).2.2
        (γ (t i)) hpV hB ε hε
      refine ⟨δ, fun _ => ⟨path_of_contDiffOn hδc fun s hs => (hδm s hs).1, hδ0, hδ1, ?_,
        fun h => by omega⟩⟩
      intro s hs
      have hmem := hball (Metric.mem_ball.mpr (hδm s hs).2)
      exact ⟨fun _ => hmem.1, fun _ => hmem.2⟩
  choose δ hδspec using hδ
  -- the series
  let a : ℕ → List (Form N) → ℂ := fun i => S (ell γ) (t i) (t (i + 1))
  let d : ℕ → List (Form N) → ℂ := fun i => S (ell (δ i)) 0 1
  let dbar : ℕ → List (Form N) → ℂ := fun i => S (ell (rev (δ i))) 0 1
  have hcancel : ∀ i, 1 ≤ i → i < k → conv (dbar i) (d i) = one := fun i _ hi =>
    S_rev_cancel (hδspec i hi.le).1
  have hd0 : dbar 0 = one := by
    obtain ⟨x, hx⟩ := (hδspec 0 (Nat.zero_le _)).2.2.2.2 (Or.inl rfl)
    show S (ell (rev (δ 0))) 0 1 = one
    have : rev (δ 0) = const x := by rw [hx]; rfl
    rw [this, S_const]
  have hdk : d k = one := by
    obtain ⟨x, hx⟩ := (hδspec k le_rfl).2.2.2.2 (Or.inr le_rfl)
    show S (ell (δ k)) 0 1 = one
    rw [hx, S_const]
  -- every piece `δᵢ⁻¹ · γᵢ · δᵢ₊₁` gives frozen periods
  have hPmem : ∀ i, i < k → ∀ w, Good w → P a d dbar i w ∈ Fz := by
    intro i hi w hw
    obtain ⟨hδi, hδi0, hδi1, hδiU, -⟩ := hδspec i hi.le
    obtain ⟨hδj, hδj0, -, hδjU, -⟩ := hδspec (i + 1) hi
    have hti := htI i hi.le
    have hti1 := htI (i + 1) hi
    have hlt := htmono i hi
    set W := {y | mf f (K i) y ≠ 0}
    have hW1 : ReaderCurveB.IsPiecewiseC1Path (V ∩ W) (rev (δ i)) :=
      path_inter (rev_path hδi) fun s hs => (hδiU (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2 hi
    have hW2 : ReaderCurveB.IsPiecewiseC1Path (V ∩ W) (restr γ (t i) (t (i + 1))) := by
      refine path_inter (restr_path hγ hti.1 hlt hti1.2) fun s hs => ?_
      refine hpiece i hi _ ⟨?_, ?_⟩
      · nlinarith [hs.1]
      · nlinarith [hs.2]
    have hW3 : ReaderCurveB.IsPiecewiseC1Path (V ∩ W) (δ (i + 1)) :=
      path_inter hδj fun s hs => by
        have := (hδjU s hs).1 (Nat.succ_pos i)
        simpa [W] using this
    have h12 : rev (δ i) 1 = restr γ (t i) (t (i + 1)) 0 := by simp [rev, restr, hδi0]
    have h23 : restr γ (t i) (t (i + 1)) 1 = δ (i + 1) 0 := by simp [restr, hδj0]
    have hρ := conc3_path hW1 hW2 hW3 h12 h23
    have hS : P a d dbar i = S (ell (conc3 (rev (δ i)) (restr γ (t i) (t (i + 1))) (δ (i + 1)))) 0 1 := by
      rw [S_conc3 hW1 hW2 hW3 h12 h23, S_restr hγ hti.1 hlt hti1.2]
      rfl
    have hρV : ReaderCurveB.IsPiecewiseC1Path V
        (conc3 (rev (δ i)) (restr γ (t i) (t (i + 1))) (δ (i + 1))) :=
      ⟨hρ.cont, fun s hs => (hρ.mem s hs).1, hρ.pieces⟩
    rw [hS, ← iterInt_eq_S hρV]
    refine TargetO.CurveSingleChartBSub.period_mem_of_chart f hf _ hρV ?_ ?_ w hw
      ⟨(K i).1, (K i).2.1, (K i).2.2, fun s hs => (hρ.mem s hs).2⟩
    · intro j
      have : conc3 (rev (δ i)) (restr γ (t i) (t (i + 1))) (δ (i + 1)) 0 = δ i 1 := by
        simp [conc3, rev]
      rw [this]; exact hδi1 j
    · intro j
      have : conc3 (rev (δ i)) (restr γ (t i) (t (i + 1))) (δ (i + 1)) 1 = δ (i + 1) 1 := by
        simp only [conc3]; norm_num
      rw [this]; exact (hδspec (i + 1) hi).2.2.1 j
  have e1 : S (ell γ) 0 1 = prodL a k := by
    have := S_cuts (ell γ) (ell_ii hγ) t k
    rwa [ht0, htk] at this
  have e2 := telescope_one a d dbar k hk hcancel hdk hd0
  rw [iterInt_eq_S hγ, e1, ← e2]
  exact prodL_mem_good _ k hPmem k le_rfl ws hws

/-- Reader B's field `F` lies in the frozen `curvePeriodField`. -/
theorem F_le : ReaderCurveB.F ≤ Fz := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨n, m, f, hf, γ, hγ, h0, h1, ws, hws, rfl⟩
  exact period_mem f hf γ hγ h0 h1 ws hws

end TargetO.CurveAssemblyBSub
