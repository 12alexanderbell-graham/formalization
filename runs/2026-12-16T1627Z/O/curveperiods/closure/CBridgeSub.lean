import Mathlib
import Readings.CurveB
import Readings.CurveC
import ComparatorChallenges.CurvePeriodSubspace
import Closure.CurveGenSub
import Closure.CurveDichotomy
import Closure.CurveSingleChartBSub

/-!
# Reader C's field `fieldF` lies in the frozen `curvePeriodField` (copy of CBridge.lean against the CurvePeriodSubspace challenge) (run 2026-12-16T1627Z)

Generators of `ReaderCurveC.fieldF`: algebraic numbers (in every intermediate field over `ℚ̄`) and reader C's
iterated integrals. For the latter, C's curve is a reader-B zero set with Jacobian rank `N - 1`, C's admissible path
is a reader-B piecewise `C¹` path, and by `path_dichotomy` the path is constant (the integral is `0` or `1`) or runs
through accumulation points only; then C's integral is reader B's integral of the translated word
(`∑ f dg ↦ ∑_j f ∂_j g dx_j`, reversed) and `period_mem_g` applies.
-/

open Set MeasureTheory

namespace TargetO.CurveCBridgeSub

local notation "Fz" => OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField
local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## Algebraic numbers -/

lemma qbar_mem {z : ℂ} (hz : z ∈ ReaderCurveC.Qbar) : z ∈ (Fz).toSubfield := by
  have : z = algebraMap ℚ̄ ℂ ⟨z, mem_algebraicClosure_iff.mpr hz⟩ := rfl
  rw [IntermediateField.mem_toSubfield, this]
  exact IntermediateField.algebraMap_mem _ _

/-! ## Polynomials with algebraic coefficients -/

lemma mem_range_iff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    p ∈ (MvPolynomial.map (algebraMap ℚ̄ ℂ) : MvPolynomial (Fin n) ℚ̄ →+* _).range ↔
      ∀ m, IsAlgebraic ℚ (p.coeff m) := by
  constructor
  · rintro ⟨q, rfl⟩ m
    rw [MvPolynomial.coeff_map]
    exact mem_algebraicClosure_iff.mp (q.coeff m).2
  · intro hp
    obtain ⟨q, hq⟩ := TargetO.CurveSingleChartBSub.exists_lift p hp
    exact ⟨q, hq⟩

/-- Reader C's form `∑ f dg` as reader B's form `∑_j (∑ f ∂_j g) dx_j`. -/
noncomputable def toB {n : ℕ} (ω : ReaderCurveC.Form n) : Fin n → MvPolynomial (Fin n) ℂ :=
  fun j => (ω.map fun p => p.1 * MvPolynomial.pderiv j p.2).sum

lemma toB_alg {n : ℕ} (ω : ReaderCurveC.Form n) (hω : ReaderCurveC.IsAlgForm ω) :
    ReaderCurveB.IsAlgForm (toB ω) := by
  intro j
  show ∀ m, IsAlgebraic ℚ ((toB ω j).coeff m)
  rw [← mem_range_iff]
  refine Subring.list_sum_mem (s := (MvPolynomial.map (algebraMap ℚ̄ ℂ) :
    MvPolynomial (Fin n) ℚ̄ →+* MvPolynomial (Fin n) ℂ).range) ?_
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  refine Subring.mul_mem _ ((mem_range_iff _).mpr (hω p hp).1) ?_
  obtain ⟨q, hq⟩ := (mem_range_iff _).mpr (hω p hp).2
  exact ⟨MvPolynomial.pderiv j q, by rw [← MvPolynomial.pderiv_map, hq]⟩

/-! ## The integrands -/

lemma pull_aux {n : ℕ} (ω : ReaderCurveC.Form n) (z v : Fin n → ℂ) :
    (ω.map fun fg => MvPolynomial.eval z fg.1 *
        ∑ j : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv j fg.2) * v j).sum =
      ReaderCurveB.formEval (toB ω) z v := by
  induction ω with
  | nil => simp [ReaderCurveB.formEval, toB]
  | cons p ω ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [ReaderCurveB.formEval, toB, List.map_cons, List.sum_cons, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma pull_eq {n : ℕ} (ω : ReaderCurveC.Form n) (γ : ℝ → Fin n → ℂ) {u : ℝ}
    (hd : DifferentiableAt ℝ γ u) :
    ReaderCurveC.pullForm ω γ u = ReaderCurveB.formEval (toB ω) (γ u) (deriv γ u) := by
  rw [deriv_pi (fun j => differentiableAt_pi.mp hd j), ← pull_aux]
  rfl

lemma iterAux_eq {n : ℕ} (γ : ℝ → Fin n → ℂ) (P : Finset ℝ) (h1 : (1 : ℝ) ∈ P)
    (hdiff : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ P → DifferentiableAt ℝ γ u) (L : List (ReaderCurveC.Form n)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ReaderCurveC.iterAux (L.map fun ω => ReaderCurveC.pullForm ω γ) s =
      ReaderCurveB.iterInt γ (L.map toB) s := by
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ (P : Set ℝ) :=
    P.finite_toSet.countable.ae_notMem _
  induction L with
  | nil =>
    intro s _
    simp [ReaderCurveC.iterAux, ReaderCurveB.iterInt]
  | cons ω L ih =>
    intro s hs
    simp only [List.map_cons]
    rw [ReaderCurveC.iterAux, ReaderCurveB.iterInt]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with u hu huI
    rw [Set.uIoc_of_le hs.1] at huI
    have hu01 : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨huI.1, lt_of_le_of_ne (huI.2.trans hs.2) (fun h => hu (by rw [Finset.mem_coe, h]; exact h1))⟩
    rw [ih u (Ioo_subset_Icc_self hu01), pull_eq ω γ (hdiff u hu01 hu)]

/-! ## Paths -/

lemma exists_sep (S : Finset ℝ) (t : ℝ) : ∃ ε > 0, ∀ c ∈ S, c ≠ t → ε ≤ |c - t| := by
  have hcl : IsClosed ((S.erase t : Finset ℝ) : Set ℝ) := (S.erase t).finite_toSet.isClosed
  have ht : t ∈ ((S.erase t : Finset ℝ) : Set ℝ)ᶜ := by simp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl t ht
  refine ⟨ε, hε, fun c hc hct => ?_⟩
  by_contra h
  rw [not_le] at h
  have hcb : c ∈ Metric.ball t ε := by rw [Metric.mem_ball, Real.dist_eq]; exact h
  exact hball hcb (by simp [hc, hct])

lemma continuousOn_of_pieces {N : ℕ} (γ : ℝ → Fin N → ℂ) (S : Finset ℝ)
    (hS : ∀ a b : ℝ, a < b → Icc a b ⊆ Icc (0 : ℝ) 1 → (∀ c ∈ S, c ∉ Ioo a b) →
      ContDiffOn ℝ 1 γ (Icc a b)) : ContinuousOn γ (Icc 0 1) := by
  intro t ht
  obtain ⟨ε, hε, hsep⟩ := exists_sep S t
  have hright : ContinuousWithinAt γ (Icc t 1) t := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, Icc_self]; exact continuousWithinAt_singleton
    · set b := min (t + ε) 1 with hb
      have htb : t < b := lt_min (by linarith) h
      have hc := (hS t b htb (Icc_subset_Icc ht.1 (min_le_right _ _)) (fun c hc hcI => by
        have h1 := hsep c hc (ne_of_gt hcI.1)
        have h2 : c < t + ε := hcI.2.trans_le (min_le_left _ _)
        rw [abs_of_pos (by linarith [hcI.1])] at h1
        linarith)).continuousOn t ⟨le_rfl, htb.le⟩
      exact hc.mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun x hx => ⟨hx.2.1, le_of_lt hx.1⟩⟩)
  have hleft : ContinuousWithinAt γ (Icc 0 t) t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, Icc_self]; exact continuousWithinAt_singleton
    · set a := max (t - ε) 0 with ha
      have hat : a < t := max_lt (by linarith) h
      have hc := (hS a t hat (Icc_subset_Icc (le_max_right _ _) ht.2) (fun c hc hcI => by
        have h1 := hsep c hc (ne_of_lt hcI.2)
        have h2 : t - ε < c := (le_max_left _ _).trans_lt hcI.1
        rw [abs_of_neg (by linarith [hcI.2])] at h1
        linarith)).continuousOn t ⟨hat.le, le_rfl⟩
      exact hc.mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat, fun x hx => ⟨le_of_lt hx.1, hx.2.2⟩⟩)
  rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
  exact hleft.union hright

/-- Reader C's equations as a reader-B family. -/
def eqsF (C : ReaderCurveC.SmoothAffineCurve) : Fin C.eqs.length → MvPolynomial (Fin C.n) ℂ :=
  fun i => C.eqs.get i

lemma zeroSet_eq (C : ReaderCurveC.SmoothAffineCurve) :
    ReaderCurveB.zeroSet (eqsF C) = C.points := by
  ext z
  simp only [ReaderCurveB.zeroSet, ReaderCurveC.SmoothAffineCurve.points, Set.mem_setOf_eq, eqsF]
  constructor
  · intro h f hf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

lemma isPiecewiseC1 (C : ReaderCurveC.SmoothAffineCurve) (γ : ℝ → Fin C.n → ℂ)
    (hγ : ReaderCurveC.IsAdmissiblePath C γ) :
    ReaderCurveB.IsPiecewiseC1Path (ReaderCurveB.zeroSet (eqsF C)) γ := by
  classical
  obtain ⟨hmem, S, hS⟩ := hγ
  refine ⟨continuousOn_of_pieces γ S hS, fun t ht => (zeroSet_eq C).symm ▸ hmem t ht, ?_⟩
  refine ⟨insert 0 (insert 1 (S.filter (fun c => c ∈ Ioo (0 : ℝ) 1))), by simp, by simp, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_filter] at hc
    rcases hc with rfl | rfl | ⟨-, hc⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact Ioo_subset_Icc_self hc
  · intro a ha b hb hab hnone
    have hI : ∀ c ∈ insert (0 : ℝ) (insert 1 (S.filter (fun c => c ∈ Ioo (0 : ℝ) 1))),
        c ∈ Icc (0 : ℝ) 1 := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_filter] at hc
      rcases hc with rfl | rfl | ⟨-, hc⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact Ioo_subset_Icc_self hc
    refine hS a b hab (Icc_subset_Icc (hI a ha).1 (hI b hb).2) ?_
    intro c hc hcI
    refine hnone c ?_ hcI
    simp only [Finset.mem_insert, Finset.mem_filter]
    exact Or.inr (Or.inr ⟨hc, (hI a ha).1.trans_lt hcI.1, hcI.2.trans_le (hI b hb).2⟩)

/-! ## Constant paths -/

lemma pullForm_const {n : ℕ} (ω : ReaderCurveC.Form n) (γ : ℝ → Fin n → ℂ)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ReaderCurveC.pullForm ω γ u = 0 := by
  have hd : ∀ j : Fin n, deriv (fun s => γ s j) u = 0 := by
    intro j
    have : (fun s => γ s j) =ᶠ[nhds u] fun _ => γ 0 j := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      rw [hc v (Ioo_subset_Icc_self hv)]
    rw [this.deriv_eq, deriv_const]
  simp [ReaderCurveC.pullForm, ReaderCurveC.pullPair, hd]

lemma iteratedIntegral_const {n : ℕ} (γ : ℝ → Fin n → ℂ) (hc : ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0)
    (word : List (ReaderCurveC.Form n)) :
    ReaderCurveC.iteratedIntegral γ word = 0 ∨ ReaderCurveC.iteratedIntegral γ word = 1 := by
  unfold ReaderCurveC.iteratedIntegral
  rcases h : (word.map (fun ω => ReaderCurveC.pullForm ω γ)).reverse with _ | ⟨φ, w⟩
  · right; rfl
  · left
    have hφ : φ ∈ word.map (fun ω => ReaderCurveC.pullForm ω γ) := by
      rw [← List.mem_reverse, h]; exact List.mem_cons_self
    obtain ⟨ω, -, rfl⟩ := List.mem_map.mp hφ
    rw [ReaderCurveC.iterAux]
    have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({1} : Set ℝ) :=
      (Set.countable_singleton (1 : ℝ)).ae_notMem _
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ)) ?_, intervalIntegral.integral_zero]
    filter_upwards [hae] with u hu huI
    rw [Set.uIoc_of_le zero_le_one] at huI
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨huI.1, lt_of_le_of_ne huI.2 hu⟩
    rw [pullForm_const ω γ hc hu01, mul_zero]

/-! ## Iterated integrals -/

lemma iteratedIntegral_mem (C : ReaderCurveC.SmoothAffineCurve) (γ : ℝ → Fin C.n → ℂ)
    (word : List (ReaderCurveC.Form C.n)) (hγ : ReaderCurveC.IsAdmissiblePath C γ)
    (hend : ∀ i : Fin C.n, γ 0 i ∈ ReaderCurveC.Qbar ∧ γ 1 i ∈ ReaderCurveC.Qbar)
    (hword : ∀ ω ∈ word, ReaderCurveC.IsAlgForm ω) :
    ReaderCurveC.iteratedIntegral γ word ∈ (Fz).toSubfield := by
  have hrank : ∀ z ∈ ReaderCurveB.zeroSet (eqsF C),
      (ReaderCurveB.jacobian (eqsF C) z).rank = C.n - 1 := by
    intro z hz
    rw [zeroSet_eq] at hz
    exact C.jacobian_rank z hz
  have hf1 : ∀ i, ReaderCurveB.IsAlgPoly (eqsF C i) := fun i => C.eqs_qbar _ (List.get_mem _ _)
  have hpath := isPiecewiseC1 C γ hγ
  rcases TargetO.CurveDichotomy.path_dichotomy (eqsF C) hrank γ hpath.cont hpath.mem with
    hacc | hconst
  · obtain ⟨P, h0, h1, -, hP⟩ := hpath.pieces
    have hdiff : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ P → DifferentiableAt ℝ γ u := fun u hu huP =>
      TargetO.CurveSingleChartBSub.differentiableAt_of_notMem γ P h0 h1 hP hu huP
    have heq : ReaderCurveC.iteratedIntegral γ word =
        ReaderCurveB.iterInt γ (word.reverse.map toB) 1 := by
      rw [ReaderCurveC.iteratedIntegral, ← List.map_reverse]
      exact iterAux_eq γ P h1 hdiff word.reverse 1 ⟨zero_le_one, le_rfl⟩
    rw [heq, IntermediateField.mem_toSubfield]
    refine TargetO.CurveAssemblyBSub.period_mem_g (eqsF C) hf1 hrank γ hpath hacc
      (fun j => (hend j).1) (fun j => (hend j).2) _ ?_
    intro ω' hω'
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hω'
    exact toB_alg ω (hword ω (List.mem_reverse.mp hω))
  · rcases iteratedIntegral_const γ hconst word with h | h
    · rw [h]; exact zero_mem _
    · rw [h]; exact one_mem _

theorem fieldF_le : ReaderCurveC.fieldF ≤ (Fz).toSubfield := by
  rw [ReaderCurveC.fieldF, Subfield.closure_le]
  rintro z (hz | ⟨C, γ, word, hγ, hend, hword, rfl⟩)
  · exact qbar_mem hz
  · exact iteratedIntegral_mem C γ word hγ hend hword

end TargetO.CurveCBridgeSub

#print axioms TargetO.CurveCBridgeSub.fieldF_le
