import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC

noncomputable section

open MeasureTheory Set OAI.BoltzmannNonuniqueness

namespace ClosureBz.Test

theorem renorm_of (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (h0 : β 0 = 0)
    (hC : ∃ C : ℝ, ∀ z : ℝ, 0 ≤ z → |deriv β z| ≤ C / (1 + z)) :
    ∃ b : Renormalization, b.toFun = β ∧ ∀ z, 0 ≤ z → derivWithin b.toFun (Ici 0) z = deriv β z := by
  obtain ⟨C, hC⟩ := hC
  have hd : Differentiable ℝ β := hβ.differentiable one_ne_zero
  have hw : ∀ z, 0 ≤ z → derivWithin β (Ici 0) z = deriv β z := fun z hz =>
    (hd z).derivWithin ((uniqueDiffOn_Ici 0) z hz)
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    simp only [add_zero, div_one] at this
    exact (abs_nonneg _).trans this
  refine ⟨⟨β, hβ.contDiffOn, h0, C, hC0, fun z hz => ?_⟩, rfl, hw⟩
  rw [hw z hz]
  exact hC z hz

/-- canonical representative in `[0,1)³` -/
def repX (x : Position) : ReaderBzC.Xs := fun i => ((AddCircle.equivIco (1 : ℝ) 0) (x i) : ℝ)

def piX (x : ReaderBzC.Xs) : Position := fun i => (x i : AddCircle (1 : ℝ))

lemma repX_piX_apply (y : ReaderBzC.Xs) (i : Fin 3) : repX (piX y) i = Int.fract (y i) := by
  simp [repX, piX]

lemma repX_piX_of_mem {x : ReaderBzC.Xs} (hx : x ∈ ReaderBzC.cube) : repX (piX x) = x := by
  funext i
  rw [repX_piX_apply]
  have h := hx i (mem_univ _)
  exact Int.fract_eq_self.mpr h

lemma torusProjection_eq (y : Velocity) : torusProjection y = piX (WithLp.ofLp y) := rfl


section Periodic
variable {φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ}

lemma shift_int (hp : ∀ t x v (i : Fin 3), φ t (x + (Pi.single i 1 : ReaderBzC.Xs)) v = φ t x v)
    (t : ℝ) (x : ReaderBzC.Xs) (v : ReaderBzC.Vel) (i : Fin 3) (n : ℤ) :
    φ t (x + (n : ℝ) • (Pi.single i 1 : ReaderBzC.Xs)) v = φ t x v := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← hp t (x + ((k : ℤ) : ℝ) • (Pi.single i 1 : ReaderBzC.Xs)) v i]
    congr 1
    push_cast
    module
  | pred k ih =>
    rw [← ih, ← hp t (x + ((-(k : ℤ) - 1 : ℤ) : ℝ) • (Pi.single i 1 : ReaderBzC.Xs)) v i]
    congr 1
    push_cast
    module

lemma periodic_repX (hp : ∀ t x v (i : Fin 3), φ t (x + (Pi.single i 1 : ReaderBzC.Xs)) v = φ t x v)
    (t : ℝ) (y : ReaderBzC.Xs) (v : ReaderBzC.Vel) : φ t (repX (piX y)) v = φ t y v := by
  have e : repX (piX y) = ((y + ((-⌊y 0⌋ : ℤ) : ℝ) • (Pi.single 0 1 : ReaderBzC.Xs))
      + ((-⌊y 1⌋ : ℤ) : ℝ) • (Pi.single 1 1 : ReaderBzC.Xs))
      + ((-⌊y 2⌋ : ℤ) : ℝ) • (Pi.single 2 1 : ReaderBzC.Xs) := by
    funext j
    rw [repX_piX_apply, Int.fract]
    fin_cases j <;> simp [-Int.self_sub_floor] <;> ring
  rw [e, shift_int hp, shift_int hp, shift_int hp]

end Periodic

/-- time cutoff, `1` on `[-1, ∞)`, `0` on `(-∞, -2]` -/
def chi (t : ℝ) : ℝ := Real.smoothTransition (t + 2)

lemma chi_eq_one {t : ℝ} (ht : -1 ≤ t) : chi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma chi_eq_zero {t : ℝ} (ht : t ≤ -2) : chi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma contDiff_chi {n : ℕ∞} : ContDiff ℝ n chi :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

section Test
variable (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ)

def psiFun (t : ℝ) (x : Position) (v : Velocity) : ℝ := chi t * φ t (repX x) v

lemma lifted_eq (hp : ∀ t x v (i : Fin 3), φ t (x + (Pi.single i 1 : ReaderBzC.Xs)) v = φ t x v) :
    (fun p : LiftedSpaceTimePhase => psiFun φ p.1 (torusProjection p.2.1) p.2.2)
      = fun p => chi p.1 * φ p.1 (WithLp.ofLp p.2.1) p.2.2 := by
  funext p
  simp only [psiFun, torusProjection_eq, periodic_repX hp]

lemma contDiff_lift {n : WithTop ℕ∞}
    (hs : ContDiff ℝ n (fun q : ℝ × ReaderBzC.Xs × ReaderBzC.Vel => φ q.1 q.2.1 q.2.2)) :
    ContDiff ℝ n (fun p : LiftedSpaceTimePhase => φ p.1 (WithLp.ofLp p.2.1) p.2.2) :=
  hs.comp (contDiff_fst.prodMk ((PiLp.contDiff_ofLp.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)))

def psi (hφ : ReaderBzC.IsTest φ) : KineticTest where
  toFun := psiFun φ
  regular := by
    rw [lifted_eq φ hφ.2.1]
    exact (contDiff_chi.comp contDiff_fst).mul (contDiff_lift φ hφ.1)
  compact_time_velocity := by
    obtain ⟨R, hR⟩ := hφ.2.2
    refine ⟨max R 2, lt_max_of_lt_right two_pos, fun t x v h => ?_⟩
    simp only [psiFun]
    rcases h with h | h
    · rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht] at h
        rw [hR t _ v (Or.inl (lt_of_le_of_lt (le_max_left _ _) h)), mul_zero]
      · rw [abs_of_neg ht] at h
        rw [chi_eq_zero (by linarith [le_max_right R 2]), zero_mul]
    · rw [hR t _ v (Or.inr (lt_of_le_of_lt (le_max_left _ _) h)), mul_zero]

lemma transport_aux
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ReaderBzC.Xs × ReaderBzC.Vel => φ q.1 q.2.1 q.2.2))
    (t : ℝ) (ht : 0 ≤ t) (x : ReaderBzC.Xs) (v : ReaderBzC.Vel) :
    fderiv ℝ (fun p : LiftedSpaceTimePhase => chi p.1 * φ p.1 (WithLp.ofLp p.2.1) p.2.2)
      (t, WithLp.toLp 2 x, v) (1, v, 0) = ReaderBzC.Dt φ t x v := by
  set H : LiftedSpaceTimePhase → ℝ := fun p => φ p.1 (WithLp.ofLp p.2.1) p.2.2 with hHdef
  have hev : (fun p : LiftedSpaceTimePhase => chi p.1 * φ p.1 (WithLp.ofLp p.2.1) p.2.2)
      =ᶠ[nhds (t, WithLp.toLp 2 x, v)] H := by
    have hm : {p : LiftedSpaceTimePhase | -1 < p.1} ∈ nhds (t, WithLp.toLp 2 x, v) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by show (-1 : ℝ) < t; linarith)
    filter_upwards [hm] with p hp
    simp only [hHdef, chi_eq_one hp.le, one_mul]
  rw [hev.fderiv_eq]
  have hHd : Differentiable ℝ H := (contDiff_lift φ hs).differentiable (by simp)
  set H' := fderiv ℝ H (t, WithLp.toLp 2 x, v) with hH'def
  have hH : HasFDerivAt H H' (t, WithLp.toLp 2 x, v) := (hHd _).hasFDerivAt
  have h1 : HasDerivAt (fun s => φ s x v) (H' (1, 0, 0)) t := by
    have hγ : HasDerivAt (fun s : ℝ => ((s, WithLp.toLp 2 x, v) : LiftedSpaceTimePhase)) (1, 0, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    exact hH.comp_hasDerivAt t hγ
  let D : ReaderBzC.Xs →L[ℝ] LiftedSpaceTimePhase :=
    (0 : ReaderBzC.Xs →L[ℝ] ℝ).prod
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.prod 0)
  have h2 : HasFDerivAt (fun y : ReaderBzC.Xs => φ t y v) (H'.comp D) x := by
    have hγ : HasFDerivAt (fun y : ReaderBzC.Xs => ((t, WithLp.toLp 2 y, v) : LiftedSpaceTimePhase)) D x :=
      (hasFDerivAt_const t x).prodMk ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 x).prodMk (hasFDerivAt_const v x))
    exact hH.comp x hγ
  have hlin : ∀ w : ReaderBzC.Xs, (H'.comp D) w = ∑ i, w i * (H'.comp D) (Pi.single i 1) := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (w i) : ReaderBzC.Xs) = w i • (Pi.single i (1 : ℝ) : ReaderBzC.Xs) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have hsplit : H' (1, v, 0) = H' (1, 0, 0) + (H'.comp D) (WithLp.ofLp v) := by
    rw [ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    simp [D]
  unfold ReaderBzC.Dt
  rw [h1.deriv, h2.fderiv, hsplit, hlin]

theorem test_of (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ) (hφ : ReaderBzC.IsTest φ) :
    ∃ ψ : KineticTest,
      (∀ t, -1 ≤ t → ∀ (x : ReaderBzC.Xs) v, ψ.toFun t (fun i => (x i : AddCircle (1 : ℝ))) v = φ t x v) ∧
      (∀ t, 0 ≤ t → ∀ x ∈ ReaderBzC.cube, ∀ v,
        ψ.transportDerivative t ((fun i => (x i : AddCircle (1 : ℝ))), v) = ReaderBzC.Dt φ t x v) := by
  refine ⟨psi φ hφ, fun t ht x v => ?_, fun t ht x hx v => ?_⟩
  · show chi t * φ t (repX (piX x)) v = φ t x v
    rw [chi_eq_one ht, periodic_repX hφ.2.1, one_mul]
  · show fderiv ℝ (fun p : LiftedSpaceTimePhase => psiFun φ p.1 (torusProjection p.2.1) p.2.2)
      (t, torusRepresentative (piX x), v) (1, v, 0) = _
    rw [lifted_eq φ hφ.2.1]
    have hrep : torusRepresentative (piX x) = WithLp.toLp 2 x := by
      show WithLp.toLp 2 (repX (piX x)) = _
      rw [repX_piX_of_mem hx]
    rw [hrep]
    exact transport_aux φ hφ.1 t ht x v

end Test

#print axioms renorm_of
#print axioms test_of

end ClosureBz.Test
