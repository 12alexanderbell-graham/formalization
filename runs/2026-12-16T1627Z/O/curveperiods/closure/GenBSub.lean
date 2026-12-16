import Mathlib
import Readings.CurveB
import ComparatorChallenges.CurvePeriodSubspace
import Closure.CurveSingleChartBSub
import Closure.CurveLocal
import Closure.CurveAssemblyBSub

/-!
# (Copy of GenB.lean against the CurvePeriodSubspace challenge, which redeclares `curvePeriodField`.) The B route with the accumulation-point condition asked only along the path (run 2026-12-16T1627Z)

Copies of `exists_local_param`, `exists_alg_path` (`Closure.CurveLocal`), `period_mem_of_chart`
(`Closure.CurveSingleChartB`) and `period_mem` (`Closure.CurveAssemblyB`) with reader B's
`IsSmoothAffineCurveEqs f` replaced by what the proofs use: algebraic coefficients, Jacobian rank `N - 1` on the
zero set, and `AccPt` at the points of the path only. Reader C's curves may have isolated points (for instance
`x² = 0`), so B's hypothesis does not hold for them; along a path that is not constant it holds (`Closure.CurveC`).
The proofs are the originals with those three substitutions.
-/

open MvPolynomial MeasureTheory

namespace TargetO.CurveLocal

lemma exists_local_param_g {N m n : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ) (σ : Fin N ≃ Fin n ⊕ Unit)
    (e : Fin n → Fin m) (p : Fin N → ℂ)
    (hp : p ∈ ReaderCurveB.zeroSet f) (hacc : AccPt p (Filter.principal (ReaderCurveB.zeroSet f)))
    (hmin : minorAt f σ e p ≠ 0) :
    ∃ r > 0, ∃ φ : ℂ → Fin N → ℂ, DifferentiableOn ℂ φ (Metric.ball (p (kk σ)) r) ∧
      φ (p (kk σ)) = p ∧
      ∀ w ∈ Metric.ball (p (kk σ)) r, φ w ∈ ReaderCurveB.zeroSet f ∧ φ w (kk σ) = w := by
  obtain ⟨φ, hφp, hgr, huniq⟩ := exists_local_graph f σ e p (fun i => hp (e i)) hmin
  set c := p (kk σ) with hc
  -- every equation vanishes along the graph near `c`
  have hall : ∀ l, ∀ᶠ w in nhds c, eval (φ w) (f l) = 0 := by
    intro l
    obtain ⟨r0, hr0, hb0⟩ := Metric.mem_nhds_iff.mp hgr
    have hdiff : DifferentiableOn ℂ (fun w => eval (φ w) (f l)) (Metric.ball c r0) := by
      intro w hw
      exact ((differentiable_eval (f l) (φ w)).comp w (hb0 hw).1).differentiableWithinAt
    have han : AnalyticAt ℂ (fun w => eval (φ w) (f l)) c :=
      hdiff.analyticAt (Metric.ball_mem_nhds c hr0)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      -- a neighbourhood `s` of `c` on which the function has no zero except possibly at `c`
      rw [eventually_nhdsWithin_iff] at h
      have hU : {x : Fin N → ℂ | x (kk σ) ∈ {w | w ∈ ({c}ᶜ : Set ℂ) → eval (φ w) (f l) ≠ 0}} ∩
          {x | (∀ i, eval x (f (e i)) = 0) → φ (x (kk σ)) = x} ∈ nhds p := by
        refine Filter.inter_mem ?_ huniq
        exact (continuous_apply (kk σ)).continuousAt.preimage_mem_nhds h
      obtain ⟨y, ⟨⟨hy1, hy2⟩, hyZ⟩, hyne⟩ := (accPt_iff_nhds.mp hacc) _ hU
      have hyk : y (kk σ) ≠ c := by
        intro hyc
        apply hyne
        rw [← hy2 (fun i => hyZ (e i)), hyc, hφp]
      apply hy1 hyk
      rw [hy2 (fun i => hyZ (e i))]
      exact hyZ l
  have hev := hgr.and (Filter.eventually_all.mpr hall)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, φ, fun w hw => (hb hw).1.1.differentiableWithinAt, hφp, fun w hw => ⟨(hb hw).2, (hb hw).1.2.2⟩⟩
end TargetO.CurveLocal

namespace TargetO.CurveLocal

theorem exists_alg_path_g {N m n : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hf1 : ∀ i, ReaderCurveB.IsAlgPoly (f i))
    (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m)
    (p : Fin N → ℂ) (hp : p ∈ ReaderCurveB.zeroSet f)
    (hacc : AccPt p (Filter.principal (ReaderCurveB.zeroSet f)))
    (hmin : (Matrix.of fun i j : Fin n =>
          MvPolynomial.eval p (MvPolynomial.pderiv (σ.symm (Sum.inl j)) (f (e i)))).det ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ → Fin N → ℂ, ContDiffOn ℝ 1 δ (Set.Icc 0 1) ∧ δ 0 = p ∧ (∀ j, IsAlgebraic ℚ (δ 1 j)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, δ t ∈ ReaderCurveB.zeroSet f ∧ dist (δ t) p < ε := by
  have hmin' : minorAt f σ e p ≠ 0 := hmin
  obtain ⟨r, hr, φ, hφd, hφp, hφ⟩ := exists_local_param_g f σ e p hp hacc hmin'
  set c := p (kk σ) with hc
  have hφc : ContinuousAt φ c :=
    (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
  have h1 : ∀ᶠ w in nhds c, dist (φ w) p < ε := by
    have := hφc (by rw [hφp]; exact Metric.ball_mem_nhds p hε)
    exact this
  have h2 : ∀ᶠ w in nhds c, minorAt f σ e (φ w) ≠ 0 := by
    have hc2 : ContinuousAt (fun w => minorAt f σ e (φ w)) c :=
      (continuous_minorAt f σ e).continuousAt.comp hφc
    have := hc2.eventually (isOpen_ne.mem_nhds (by simpa [hφp] using hmin'))
    exact this
  have h3 : ∀ᶠ w in nhds c, w ∈ Metric.ball c r := Metric.ball_mem_nhds c hr
  obtain ⟨r1, hr1, hball⟩ := Metric.mem_nhds_iff.mp (h1.and (h2.and h3))
  obtain ⟨w, hwalg, hw⟩ := exists_alg_near c hr1
  let a : ℝ → ℂ := fun t => c + (t : ℂ) * (w - c)
  have ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, a t ∈ Metric.ball c r1 := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [a, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1]
    calc t * ‖w - c‖ ≤ 1 * ‖w - c‖ := by gcongr; exact ht.2
      _ < r1 := by rw [one_mul, ← dist_eq_norm]; exact hw
  refine ⟨fun t => φ (a t), ?_, ?_, ?_, ?_⟩
  · have hcd : ContDiffOn ℂ 1 φ (Metric.ball c r) := hφd.contDiffOn Metric.isOpen_ball
    have hcdR : ContDiffOn ℝ 1 φ (Metric.ball c r) := hcd.restrict_scalars ℝ
    have ha_cd : ContDiff ℝ 1 a :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    refine hcdR.comp ha_cd.contDiffOn ?_
    intro t ht
    exact (hball (ha t ht)).2.2
  · simp [a, hφp]
  · have hw1 : a 1 = w := by simp [a]
    simp only [hw1]
    have hwb : w ∈ Metric.ball c r := (hball (Metric.mem_ball.mpr hw)).2.2
    obtain ⟨hz, hk⟩ := hφ w hwb
    exact isAlgebraic_of_minor f σ e hf1 (φ w) (fun i => hz (e i)) (by rw [hk]; exact hwalg)
      (hball (Metric.mem_ball.mpr hw)).2.1
  · intro t ht
    have hb := hball (ha t ht)
    exact ⟨(hφ _ hb.2.2).1, hb.1⟩

end TargetO.CurveLocal

namespace TargetO.CurveSingleChartBSub

local notation "ℚ̄" => algebraicClosure ℚ ℂ

open TargetO.CurveChart

theorem period_mem_of_chart_g {N m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hf1 : ∀ i, ReaderCurveB.IsAlgPoly (f i))
    (γ : ℝ → Fin N → ℂ) (hγ : ReaderCurveB.IsPiecewiseC1Path (ReaderCurveB.zeroSet f) γ)
    (h0 : ∀ j, IsAlgebraic ℚ (γ 0 j)) (h1 : ∀ j, IsAlgebraic ℚ (γ 1 j))
    (ws : List (Fin N → MvPolynomial (Fin N) ℂ)) (hws : ∀ ω ∈ ws, ReaderCurveB.IsAlgForm ω)
    (hchart : ∃ (n : ℕ) (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (Matrix.of fun i j : Fin n =>
          MvPolynomial.eval (γ t) (MvPolynomial.pderiv (σ.symm (Sum.inl j)) (f (e i)))).det ≠ 0) :
    ReaderCurveB.iterInt γ ws 1 ∈
      OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField := by
  obtain ⟨n, σ, e, hmin⟩ := hchart
  obtain ⟨P, hP0, hP1, hPI, hPc⟩ := hγ.pieces
  set fl : Fin n → MvPolynomial (Fin N) ℚ̄ := fun i => liftP (f (e i)) with hfl_def
  have hfl : ∀ i, map (algebraMap ℚ̄ ℂ) (fl i) = f (e i) := fun i => map_liftP _ (hf1 (e i))
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, aeval (γ s) (fl i) = 0 := by
    intro s hs i
    rw [aeval_eq_eval_map, hfl]
    exact hγ.mem s hs (e i)
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, D σ fl γ s ≠ 0 := by
    intro s hs
    convert hmin s hs using 1
    rw [D_eq, M, RingHom.map_det, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← pderiv_map, hfl]
  have hy := fK_vars σ fl
  obtain ⟨k, t, ht0, htk, ht⟩ := sorted_pieces P hP0 hP1 hPI
  refine IntermediateField.subset_adjoin _ _
    ⟨Chart n (fK σ fl), inferInstance, inferInstance, chart_smooth hy, c σ fl γ hzero hD,
      ?_, c_continuousOn σ fl γ hzero hD hγ.cont, ⟨k, t, ht0, htk, ?_⟩,
      c_alg σ fl γ hzero hD ⟨le_rfl, zero_le_one⟩ h0,
      c_alg σ fl γ hzero hD ⟨zero_le_one, le_rfl⟩ h1, ws.map (letter σ fl), ?_⟩
  · funext P
    simpa using chart_rank hy P
  · intro i hi
    obtain ⟨hlt, hti, hti1, hnone⟩ := ht i hi
    refine ⟨hlt, fun g => c_contDiffOn σ fl γ hzero hD ?_ (hPc _ hti _ hti1 hlt hnone) g⟩
    exact Set.Icc_subset_Icc (hPI _ hti).1 (hPI _ hti1).2
  · exact iterInt_eq σ fl γ hzero hD P hP1
      (fun u hu huP => differentiableAt_of_notMem γ P hP0 hP1 hPc hu huP) ws hws 1
      ⟨zero_le_one, le_rfl⟩

end TargetO.CurveSingleChartBSub

open TargetO.CurveChen TargetO.CurveWords TargetO.CurvePaths

namespace TargetO.CurveAssemblyBSub

local notation "Fz" => OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField

variable {N : ℕ}

theorem period_mem_g {m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hf1 : ∀ i, ReaderCurveB.IsAlgPoly (f i))
    (hrank : ∀ z ∈ ReaderCurveB.zeroSet f, (ReaderCurveB.jacobian f z).rank = N - 1)
    (γ : ℝ → Fin N → ℂ) (hγ : ReaderCurveB.IsPiecewiseC1Path (ReaderCurveB.zeroSet f) γ)
    (hacc : ∀ s ∈ Set.Icc (0 : ℝ) 1, AccPt (γ s) (Filter.principal (ReaderCurveB.zeroSet f)))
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
    have hacc := hacc 0 ⟨le_rfl, zero_le_one⟩
    rw [accPt_iff_nhds] at hacc
    obtain ⟨y, -, hy⟩ := hacc Set.univ Filter.univ_mem
    exact hy (Subsingleton.elim _ _)
  -- a chart at every point of the curve
  have hκ : ∀ x ∈ V, ∃ κ : ChartT N m, mf f κ x ≠ 0 := by
    intro x hx
    obtain ⟨n, σ, e, h⟩ := TargetO.CurveCover.exists_minor (ReaderCurveB.jacobian f x) hN
      (hrank x hx)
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
      obtain ⟨δ, hδc, hδ0, hδ1, hδm⟩ := TargetO.CurveLocal.exists_alg_path_g f hf1 (K i).2.1 (K i).2.2
        (γ (t i)) hpV (hacc _ (htI i hik.le)) hB ε hε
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
    refine TargetO.CurveSingleChartBSub.period_mem_of_chart_g f hf1 _ hρV ?_ ?_ w hw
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

end TargetO.CurveAssemblyBSub
