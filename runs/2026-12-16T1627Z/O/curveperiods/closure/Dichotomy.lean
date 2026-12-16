import Mathlib
import Readings.CurveB
import Closure.CurveLocal
import Closure.CurveCover

/-!
# A path on a zero set with Jacobian rank `N - 1` is constant or runs through accumulation points only
(run 2026-12-16T1627Z)

Reader C's curves (zero sets in ℂᴺ with Jacobian rank `N - 1` at every point) may have isolated points
(`x² = 0` in ℂ¹). Along a path the set of parameters where the point is an accumulation point of the zero set is
open (near such a point the zero set is a holomorphic graph over one coordinate, `exists_local_graph`), and so is
its complement (near an isolated point the path cannot move); `[0,1]` is connected.
-/

open MvPolynomial Filter Topology

namespace TargetO.CurveDichotomy

open TargetO.CurveLocal in
/-- `exists_local_param_g` (run 2026-12-16T1627Z, `GenB.lean`) with the uniqueness of the local graph kept:
the same proof, returning in addition the last clause of `exists_local_graph`. -/
lemma exists_local_param_u {N m n : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ) (σ : Fin N ≃ Fin n ⊕ Unit)
    (e : Fin n → Fin m) (p : Fin N → ℂ)
    (hp : p ∈ ReaderCurveB.zeroSet f) (hacc : AccPt p (Filter.principal (ReaderCurveB.zeroSet f)))
    (hmin : minorAt f σ e p ≠ 0) :
    ∃ r > 0, ∃ φ : ℂ → Fin N → ℂ, DifferentiableOn ℂ φ (Metric.ball (p (kk σ)) r) ∧
      (∀ w ∈ Metric.ball (p (kk σ)) r, φ w ∈ ReaderCurveB.zeroSet f ∧ φ w (kk σ) = w) ∧
      (∀ᶠ x in nhds p, (∀ i, eval x (f (e i)) = 0) → φ (x (kk σ)) = x) := by
  obtain ⟨φ, hφp, hgr, huniq⟩ := exists_local_graph f σ e p (fun i => hp (e i)) hmin
  set c := p (kk σ) with hc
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
  exact ⟨r, hr, φ, fun w hw => (hb hw).1.1.differentiableWithinAt,
    fun w hw => ⟨(hb hw).2, (hb hw).1.2.2⟩, huniq⟩

/-- Near an accumulation point of the zero set, every point of the zero set is an accumulation point. -/
lemma eventually_accPt {N m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hrank : ∀ z ∈ ReaderCurveB.zeroSet f, (ReaderCurveB.jacobian f z).rank = N - 1)
    (p : Fin N → ℂ) (hp : p ∈ ReaderCurveB.zeroSet f)
    (hacc : AccPt p (𝓟 (ReaderCurveB.zeroSet f))) :
    ∀ᶠ x in 𝓝 p, x ∈ ReaderCurveB.zeroSet f → AccPt x (𝓟 (ReaderCurveB.zeroSet f)) := by
  have hN : 1 ≤ N := by
    by_contra h
    obtain ⟨y, -, hy⟩ := (accPt_iff_nhds.mp hacc) Set.univ Filter.univ_mem
    exact hy (funext fun i => absurd i.2 (by omega))
  obtain ⟨n, σ, e, hmin⟩ :=
    TargetO.CurveCover.exists_minor (ReaderCurveB.jacobian f p) hN (hrank p hp)
  obtain ⟨r, hr, φ, hφd, hφ, huniq⟩ := exists_local_param_u f σ e p hp hacc hmin
  have hball : ∀ᶠ x in 𝓝 p, x (TargetO.CurveLocal.kk σ) ∈
      Metric.ball (p (TargetO.CurveLocal.kk σ)) r :=
    (continuous_apply (TargetO.CurveLocal.kk σ)).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr)
  filter_upwards [huniq, hball] with x hx hxb hxZ
  rw [accPt_iff_nhds]
  intro U hU
  have hφx : φ (x (TargetO.CurveLocal.kk σ)) = x := hx (fun i => hxZ (e i))
  have hcont : ContinuousAt φ (x (TargetO.CurveLocal.kk σ)) :=
    (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds hxb)).continuousAt
  have hS : φ ⁻¹' U ∩ Metric.ball (p (TargetO.CurveLocal.kk σ)) r ∈
      𝓝 (x (TargetO.CurveLocal.kk σ)) :=
    Filter.inter_mem (hcont.preimage_mem_nhds (by rwa [hφx])) (Metric.isOpen_ball.mem_nhds hxb)
  obtain ⟨w, hwne, hwU, hwb⟩ :=
    Filter.nonempty_of_mem (inter_mem_nhdsWithin {x (TargetO.CurveLocal.kk σ)}ᶜ hS)
  refine ⟨φ w, ⟨hwU, (hφ w hwb).1⟩, fun h => hwne ?_⟩
  have h2 := congr_fun h (TargetO.CurveLocal.kk σ)
  rwa [(hφ w hwb).2] at h2

/-- Near a point that is not an accumulation point of `Z`, the only point of `Z` is the point itself. -/
lemma eventually_eq_of_not_accPt {X : Type*} [TopologicalSpace X] {Z : Set X} {p : X}
    (h : ¬ AccPt p (𝓟 Z)) : ∀ᶠ x in 𝓝 p, x ∈ Z → x = p := by
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨U, hU, hUZ⟩ := h
  filter_upwards [hU] with x hxU hxZ
  exact hUZ x ⟨hxU, hxZ⟩

theorem path_dichotomy {N m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hrank : ∀ z ∈ ReaderCurveB.zeroSet f, (ReaderCurveB.jacobian f z).rank = N - 1)
    (γ : ℝ → Fin N → ℂ) (hγc : ContinuousOn γ (Set.Icc 0 1))
    (hγm : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ ReaderCurveB.zeroSet f) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, AccPt (γ s) (Filter.principal (ReaderCurveB.zeroSet f))) ∨
      (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s = γ 0) := by
  let A : ℝ → Prop := fun s => AccPt (γ s) (𝓟 (ReaderCurveB.zeroSet f))
  let P : ℝ → ℝ → Prop := fun a b => (A a ↔ A b) ∧ (¬ A a → γ a = γ b)
  have hloc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, P x y ∧ P y x := by
    intro x hx
    have hmemI : ∀ᶠ y in 𝓝[Set.Icc (0 : ℝ) 1] x, y ∈ Set.Icc (0 : ℝ) 1 := self_mem_nhdsWithin
    by_cases hA : A x
    · have h1 := Filter.Tendsto.eventually (hγc x hx)
        (eventually_accPt f hrank (γ x) (hγm x hx) hA)
      filter_upwards [h1, hmemI] with y hy hyI
      have hAy : A y := hy (hγm y hyI)
      exact ⟨⟨iff_of_true hA hAy, fun h => absurd hA h⟩, ⟨iff_of_true hAy hA, fun h => absurd hAy h⟩⟩
    · have h1 := Filter.Tendsto.eventually (hγc x hx) (eventually_eq_of_not_accPt hA)
      filter_upwards [h1, hmemI] with y hy hyI
      have hγy : γ y = γ x := hy (hγm y hyI)
      have hAy : A y ↔ A x := by simp only [A, hγy]
      exact ⟨⟨hAy.symm, fun _ => hγy.symm⟩, ⟨hAy, fun _ => hγy⟩⟩
  have htrans : ∀ x y z, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → z ∈ Set.Icc (0 : ℝ) 1 →
      P x y → P y z → P x z := by
    intro x y z _ _ _ hxy hyz
    exact ⟨hxy.1.trans hyz.1, fun h => (hxy.2 h).trans (hyz.2 (fun h' => h (hxy.1.mpr h')))⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hall : ∀ s ∈ Set.Icc (0 : ℝ) 1, P 0 s := fun s hs =>
    isPreconnected_Icc.induction₂' P hloc htrans h0 hs
  by_cases hA0 : A 0
  · exact Or.inl fun s hs => (hall s hs).1.mp hA0
  · exact Or.inr fun s hs => ((hall s hs).2 hA0).symm

end TargetO.CurveDichotomy

#print axioms TargetO.CurveDichotomy.path_dichotomy
