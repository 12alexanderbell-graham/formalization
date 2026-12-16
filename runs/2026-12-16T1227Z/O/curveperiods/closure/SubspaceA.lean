import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodSubspace

/-!
Closure for reader A's `reading_subspace_integer` (run 2026-12-16T1227Z, target O, curve periods)
against OpenAI's frozen statement
`OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`.
-/

namespace TargetO.CurveSubspaceA

/-- Reader A's reversed iterated integral is the frozen iterated integral of the word of
one-letter forms. -/
lemma iterRev_eq (X : ReaderCurveA.SmoothAffineCurve) (γ : ℝ → X.Point) :
    ∀ (v : List (X.A × X.A)) (s : ℝ), ReaderCurveA.iterRev X γ v s =
      OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral (fun s => γ s)
        (v.map (fun p => [p])) s
  | [], s => by
    simp [ReaderCurveA.iterRev, OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral]
  | (f, g) :: w, s => by
    rw [ReaderCurveA.iterRev, List.map_cons,
      OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [iterRev_eq X γ w t, mul_comm]

theorem F_le : ReaderCurveA.F ≤ OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField := by
  unfold ReaderCurveA.F OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField
  rw [IntermediateField.adjoin_le_iff]
  rintro z ⟨X, γ, w, h0, h1, rfl⟩
  apply IntermediateField.subset_adjoin
  refine ⟨X.A, inferInstance, inferInstance, inferInstance, γ.γ, funext X.relDimOne,
    fun f => (γ.contDiff f).continuousOn, ⟨1, fun i => (i : ℝ), by simp, by simp, ?_⟩,
    h0, h1, w.reverse.map (fun p => [p]), ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨by simp, fun f => ?_⟩
    simpa using γ.contDiff f
  · exact iterRev_eq X γ.γ w.reverse 1

/-- The sup norm of an integer vector is reader A's `intSupNorm`. -/
lemma norm_eq_intSupNorm {n : ℕ} (x : Fin n → ℤ) : ‖x‖ = ReaderCurveA.intSupNorm x := by
  unfold ReaderCurveA.intSupNorm
  have hnn : 0 ≤ ⨆ i, |(x i : ℝ)| := Real.iSup_nonneg (fun i => abs_nonneg _)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg hnn]
    intro i
    rw [Int.norm_eq_abs]
    exact le_ciSup (f := fun i => |(x i : ℝ)|) (Set.finite_range _).bddAbove i
  · apply Real.iSup_le _ (norm_nonneg _)
    intro i
    have := norm_le_pi_norm x i
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this

theorem subint_closes_A (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace) :
    type_of% @ReaderCurveA.reading_subspace_integer := by
  intro n hn S Linf hLinfF hLinf Lp hLpAlg hLp ε hε
  obtain ⟨U, hU, hx⟩ := h S (Fin n) (by simpa using hn) (Matrix.of Linf)
    (fun p => Matrix.of (Lp p.val)) hLinf (fun p => hLp p.val p.2)
    (fun i j => F_le (hLinfF i j)) (fun p i j => hLpAlg p.val p.2 i j) ε hε
  refine ⟨U, hU, fun x hx0 hle => hx x hx0 ?_⟩
  rw [norm_eq_intSupNorm]
  refine le_of_eq_of_le ?_ hle
  congr 1
  exact Finset.prod_coe_sort S
    (fun p => ∏ i, ‖∑ j, Lp p i j * ((x j : ℤ) : PadicAlgCl p)‖)

end TargetO.CurveSubspaceA
