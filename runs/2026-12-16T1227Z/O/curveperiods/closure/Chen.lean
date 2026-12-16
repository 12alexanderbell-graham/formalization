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

end TargetO.CurveChen
