import Mathlib

/-!
# Chen's concatenation formula for iterated integrals with a base point

`J a w t` is the iterated integral of the word `w` (a list of integrands `ℝ → ℂ`) from the base
point `a` to `t`, by the same recursion as the frozen `iteratedIntegral` (which is the case `a = 0`).

Hypotheses: for `J_cont` and `J_concat` every letter is assumed `Continuous` (on all of `ℝ`).
Since interval integrals are oriented and additive for arbitrary endpoints, `J_concat` then holds
for all `a b c` (no ordering `a ≤ b ≤ c` is needed).  `J_affine` needs no hypotheses at all.
-/

namespace TargetO.CurveChen

open intervalIntegral

noncomputable def J (a : ℝ) : List (ℝ → ℂ) → ℝ → ℂ
  | [], _ => 1
  | φ :: l, t => ∫ s in a..t, φ s * J a l s

@[simp] lemma J_nil (a t : ℝ) : J a [] t = 1 := rfl

lemma J_cons (a t : ℝ) (φ : ℝ → ℂ) (l : List (ℝ → ℂ)) :
    J a (φ :: l) t = ∫ s in a..t, φ s * J a l s := rfl

/-- Target 3: with continuous letters, `J a w` is continuous in the endpoint. -/
theorem J_cont (a : ℝ) (w : List (ℝ → ℂ)) (hw : ∀ φ ∈ w, Continuous φ) :
    Continuous (J a w) := by
  induction w with
  | nil => exact continuous_const
  | cons φ l ih =>
    have hφ : Continuous φ := hw φ (List.mem_cons_self ..)
    have hl : Continuous (J a l) := ih (fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ))
    have : (J a (φ :: l)) = fun t => ∫ s in a..t, φ s * J a l s := rfl
    rw [this]
    exact intervalIntegral.continuous_primitive
      (fun _ _ => (hφ.mul hl).intervalIntegrable _ _) a

/-- Target 1: Chen's concatenation formula (`J a w c` splits at `b`). -/
theorem J_concat (a b c : ℝ) (w : List (ℝ → ℂ)) (hw : ∀ φ ∈ w, Continuous φ) :
    J a w c = ∑ k ∈ Finset.range (w.length + 1), J b (w.take k) c * J a (w.drop k) b := by
  induction w generalizing c with
  | nil => simp
  | cons φ l ih =>
    have hφ : Continuous φ := hw φ (List.mem_cons_self ..)
    have hl' : ∀ ψ ∈ l, Continuous ψ := fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ)
    have hl : Continuous (J a l) := J_cont a l hl'
    have ih' : ∀ s, J a l s =
        ∑ k ∈ Finset.range (l.length + 1), J b (l.take k) s * J a (l.drop k) b :=
      fun s => ih s hl'
    have hi : ∀ x y : ℝ, IntervalIntegrable (fun s => φ s * J a l s) MeasureTheory.volume x y :=
      fun x y => (hφ.mul hl).intervalIntegrable x y
    rw [J_cons, ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero, J_nil,
      one_mul]
    rw [add_comm]
    congr 1
    simp_rw [ih', Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [J_cons, ← intervalIntegral.integral_mul_const]
      congr 1
      funext s
      ring
    · intro k _
      have hk : Continuous (J b (l.take k)) :=
        J_cont b _ (fun ψ hψ => hl' ψ (List.mem_of_mem_take hψ))
      exact ((hφ.mul (hk.mul continuous_const))).intervalIntegrable _ _

/-- The affine reparametrisation of a word: each letter `ψ` becomes `s ↦ (b - a) ψ (a + (b - a) s)`. -/
noncomputable def reparam (a b : ℝ) (w : List (ℝ → ℂ)) : List (ℝ → ℂ) :=
  w.map (fun ψ s => ((b - a : ℝ) : ℂ) * ψ (a + (b - a) * s))

/-- Change of variables, at a general endpoint. No hypotheses needed. -/
theorem J_affine_gen (a b : ℝ) (w : List (ℝ → ℂ)) (t : ℝ) :
    J 0 (reparam a b w) t = J a w (a + (b - a) * t) := by
  induction w generalizing t with
  | nil => rfl
  | cons ψ l ih =>
    simp only [reparam, List.map_cons] at ih ⊢
    rw [J_cons, J_cons]
    have : (fun s => ((b - a : ℝ) : ℂ) * ψ (a + (b - a) * s) *
        J 0 (List.map (fun ψ s => ((b - a : ℝ) : ℂ) * ψ (a + (b - a) * s)) l) s) =
        fun s => ((b - a : ℝ) : ℂ) * ((fun u => ψ u * J a l u) (a + (b - a) * s)) := by
      funext s
      rw [ih s]
      ring
    rw [this, intervalIntegral.integral_const_mul, ← Complex.real_smul]
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := t)
      (f := fun u => ψ u * J a l u) (b - a) a
    simp only [mul_zero, add_zero] at h
    exact h

/-- Target 2: the iterated integral over `[a, b]` equals the iterated integral over `[0, 1]` of the
affinely reparametrised word. -/
theorem J_affine (a b : ℝ) (w : List (ℝ → ℂ)) :
    J 0 (reparam a b w) 1 = J a w b := by
  rw [J_affine_gen]
  congr 1
  ring

/-! ## Versions under interval integrability of the letters

For a piecewise `C¹` path the letters are bounded and piecewise continuous, not continuous; the
hypothesis below (`IntervalIntegrable` on every interval) covers them. -/

/-- `J_cont` with interval-integrable (rather than continuous) letters. -/
theorem J_cont_ii (a : ℝ) (w : List (ℝ → ℂ))
    (hw : ∀ φ ∈ w, ∀ x y : ℝ, IntervalIntegrable φ MeasureTheory.volume x y) :
    Continuous (J a w) := by
  induction w with
  | nil => exact continuous_const
  | cons φ l ih =>
    have hφ := hw φ (List.mem_cons_self ..)
    have hl : Continuous (J a l) := ih (fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ))
    have : (J a (φ :: l)) = fun t => ∫ s in a..t, φ s * J a l s := rfl
    rw [this]
    exact intervalIntegral.continuous_primitive
      (fun x y => (hφ x y).mul_continuousOn hl.continuousOn) a

/-- `J_concat` with interval-integrable (rather than continuous) letters. -/
theorem J_concat_ii (a b c : ℝ) (w : List (ℝ → ℂ))
    (hw : ∀ φ ∈ w, ∀ x y : ℝ, IntervalIntegrable φ MeasureTheory.volume x y) :
    J a w c = ∑ k ∈ Finset.range (w.length + 1), J b (w.take k) c * J a (w.drop k) b := by
  induction w generalizing c with
  | nil => simp
  | cons φ l ih =>
    have hφ := hw φ (List.mem_cons_self ..)
    have hl' : ∀ ψ ∈ l, ∀ x y : ℝ, IntervalIntegrable ψ MeasureTheory.volume x y :=
      fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ)
    have hl : Continuous (J a l) := J_cont_ii a l hl'
    have ih' : ∀ s, J a l s =
        ∑ k ∈ Finset.range (l.length + 1), J b (l.take k) s * J a (l.drop k) b :=
      fun s => ih s hl'
    have hi : ∀ x y : ℝ, IntervalIntegrable (fun s => φ s * J a l s) MeasureTheory.volume x y :=
      fun x y => (hφ x y).mul_continuousOn hl.continuousOn
    rw [J_cons, ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero, J_nil,
      one_mul]
    rw [add_comm]
    congr 1
    simp_rw [ih', Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [J_cons, ← intervalIntegral.integral_mul_const]
      congr 1
      funext s
      ring
    · intro k _
      have hk : Continuous (J b (l.take k)) :=
        J_cont_ii b _ (fun ψ hψ => hl' ψ (List.mem_of_mem_take hψ))
      exact (hφ _ _).mul_continuousOn (hk.mul continuous_const).continuousOn

/-! ## Reflection: a detour `δ δ⁻¹` cancels -/

/-- If every letter is odd about `b` (as for the letters of a path with `ρ (2b - s) = ρ s`), then
`J a w` is even about `b`. -/
theorem J_reflect (a b : ℝ) (w : List (ℝ → ℂ))
    (hw : ∀ φ ∈ w, ∀ x y : ℝ, IntervalIntegrable φ MeasureTheory.volume x y)
    (hodd : ∀ φ ∈ w, ∀ s, φ (2 * b - s) = - φ s) :
    ∀ t, J a w (2 * b - t) = J a w t := by
  induction w with
  | nil => intro t; rfl
  | cons φ l ih =>
    intro t
    have hφ := hw φ (List.mem_cons_self ..)
    have hφo := hodd φ (List.mem_cons_self ..)
    have hl' : ∀ ψ ∈ l, ∀ x y : ℝ, IntervalIntegrable ψ MeasureTheory.volume x y :=
      fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ)
    have ih' := ih hl' (fun ψ hψ => hodd ψ (List.mem_cons_of_mem _ hψ))
    have hl : Continuous (J a l) := J_cont_ii a l hl'
    set g : ℝ → ℂ := fun s => φ s * J a l s with hg
    have hi : ∀ x y : ℝ, IntervalIntegrable g MeasureTheory.volume x y :=
      fun x y => (hφ x y).mul_continuousOn hl.continuousOn
    have hgo : ∀ s, g (2 * b - s) = - g s := by
      intro s
      simp only [hg, hφo, ih']
      ring
    have hI : (∫ s in t..2 * b - t, g s) = 0 := by
      have h1 := intervalIntegral.integral_comp_sub_left (a := t) (b := 2 * b - t) g (2 * b)
      simp only [hgo, intervalIntegral.integral_neg, sub_sub_cancel] at h1
      have := congrArg (fun z : ℂ => z / 2) (show (2 : ℂ) * (∫ s in t..2 * b - t, g s) = 0 by
        linear_combination -h1)
      simpa using this
    rw [← sub_eq_zero, J_cons, J_cons]
    rw [intervalIntegral.integral_interval_sub_left (hi a _) (hi a t)]
    exact hI

/-- Corollary: for a nonempty word of letters odd about `b`, `J a w (2b - a) = 0`. -/
theorem J_reflect_zero (a b : ℝ) (w : List (ℝ → ℂ))
    (hw : ∀ φ ∈ w, ∀ x y : ℝ, IntervalIntegrable φ MeasureTheory.volume x y)
    (hodd : ∀ φ ∈ w, ∀ s, φ (2 * b - s) = - φ s) (hne : w ≠ []) :
    J a w (2 * b - a) = 0 := by
  rw [J_reflect a b w hw hodd a]
  obtain ⟨φ, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [J_cons, intervalIntegral.integral_same]

end TargetO.CurveChen
