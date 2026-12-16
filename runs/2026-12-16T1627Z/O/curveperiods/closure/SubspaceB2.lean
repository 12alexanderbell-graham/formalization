import Mathlib
import Readings.CurveB
import Closure.CurveAssemblyBSub
import Closure.CurveAbvEmbed

/-!
Closure for reader B's `reading_subspace_integer` (run 2026-12-16T1427Z, target O, curve periods)
against OpenAI's frozen statement
`OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`.

Reader B quantifies over an arbitrary absolute value `abv p` on `ℚ̄ = algebraicClosure ℚ ℂ`
extending the `p`-adic absolute value of `ℚ`; the frozen statement uses the norm of
`PadicAlgCl p`.  The bridge is the classical fact `abv_eq_norm_embedding` (every such absolute
value is `‖ι ·‖` for a field embedding `ι : ℚ̄ →+* PadicAlgCl p`), proved in `Closure.CurveAbvEmbed`
(run 2026-12-16T1627Z; this file is the 1427Z `SubspaceB.lean` with that lemma imported).
-/

namespace TargetO.CurveSubspaceB

open ReaderCurveB

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Proved in `Closure.CurveAbvEmbed` (run 2026-12-16T1627Z). -/
lemma abv_eq_norm_embedding (p : ℕ) [Fact p.Prime] (v : AbsoluteValue Qbar ℝ)
    (hv : ∀ q : ℚ, v (q : Qbar) = (padicNorm p q : ℝ)) :
    ∃ ι : Qbar →+* PadicAlgCl p, ∀ y, ‖ι y‖ = v y :=
  TargetO.CurveAbvEmbed.abv_eq_norm_embedding p v hv

/-- Linear independence of the rows of a square matrix is preserved by a ring hom of fields. -/
lemma li_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {n : ℕ}
    (M : Fin n → Fin n → K) (h : LinearIndependent K M) :
    LinearIndependent L (Matrix.of fun i j => f (M i j)).row := by
  have h' : LinearIndependent K (Matrix.of M).row := h
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h' ⊢
  have : (Matrix.of fun i j => f (M i j)) = f.mapMatrix (Matrix.of M) := rfl
  rw [this, ← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero f).mpr h'.ne_zero)

/-- The sup norm of an integer vector equals that of its real cast. -/
lemma norm_int_eq_real {n : ℕ} (x : Fin n → ℤ) : ‖x‖ = ‖fun i => (x i : ℝ)‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have := norm_le_pi_norm (fun i => (x i : ℝ)) i
    rw [Int.norm_eq_abs]
    rwa [Real.norm_eq_abs] at this
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have := norm_le_pi_norm x i
    rw [Int.norm_eq_abs] at this
    rwa [Real.norm_eq_abs]

theorem subint_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace) :
    type_of% @ReaderCurveB.reading_subspace_integer := by
  classical
  intro n hn A hAF hAli S hS B hBli abv habv ε hε
  let S' : Finset Nat.Primes := S.subtype Nat.Prime
  have hmemS : ∀ p : S', p.val.val ∈ S := fun p => Finset.mem_subtype.mp p.2
  have hemb : ∀ p : S', ∃ ι : Qbar →+* PadicAlgCl p.val.val,
      ∀ y, ‖ι y‖ = abv p.val.val y := fun p =>
    abv_eq_norm_embedding _ (abv _) (habv _ (hmemS p))
  choose ι hι using hemb
  obtain ⟨U, hU, hx⟩ := h S' (Fin n) (by simpa using hn)
    (Matrix.of fun i j => ((A i j : ℝ) : ℂ))
    (fun p => Matrix.of fun i j => ι p (B p.val.val i j))
    (li_map Complex.ofRealHom A hAli)
    (fun p => li_map (ι p) (B p.val.val) (hBli _ (hmemS p)))
    (fun i j => TargetO.CurveAssemblyBSub.F_le (hAF i j))
    (fun p i j => ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (B p.val.val i j)).algHom
      (ι p).toRatAlgHom))
    ε hε
  refine ⟨U, hU, fun x hle => ?_⟩
  have hnn : 0 ≤ (∏ i, |∑ j, A i j * (x j : ℝ)|) *
      (∏ p ∈ S, ∏ i, abv p (∑ j, B p i j * (x j : Qbar))) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (abv _).nonneg _)
  by_cases hx0 : x = 0
  · exfalso
    subst hx0
    have h0 : ‖fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)‖ ^ (-ε) = 0 := by
      simp only [Pi.zero_apply, Int.cast_zero]
      rw [show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl, norm_zero,
        Real.zero_rpow (by linarith)]
    rw [h0] at hle
    linarith
  refine hx x hx0 ?_
  rw [norm_int_eq_real]
  refine le_of_eq_of_le ?_ hle.le
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  · have : ∀ p : S', ∏ i, ‖(Matrix.of fun i j => ι p (B p.val.val i j)).mulVec
        (fun j => ((x j : ℤ) : PadicAlgCl p.val.val)) i‖ =
        ∏ i, abv p.val.val (∑ j, B p.val.val i j * (x j : Qbar)) := by
      intro p
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hι p]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, map_intCast]
    rw [Finset.prod_congr rfl fun p _ => this p]
    rw [Finset.prod_coe_sort S' (fun p => ∏ i, abv p.val (∑ j, B p.val i j * (x j : Qbar)))]
    refine (Finset.prod_subtype_eq_prod_filter (s := S) (p := Nat.Prime)
      (fun p => ∏ i, abv p (∑ j, B p i j * (x j : Qbar)))).trans ?_
    rw [Finset.filter_true_of_mem hS]

end TargetO.CurveSubspaceB

#print axioms TargetO.CurveSubspaceB.subint_closes_B
