import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces
import Closure.BColl
import Closure.BFiber
import Closure.BCollA

/-!
# W19 `B2Coll` (run 2026-12-09T1828Z, wave 5): reader B2's collision integrability clauses

For a frozen solution `AdmissibleGlobal f₀ F` and a good representative `Ft` (jointly measurable,
pointwise nonnegative, `Ft t = F t` a.e. for `t ≥ 0`), reader B2's solution
`FB t p = Ft t (liftP p)` satisfies
* `collision_integrable` : conjunct (ii) of `ReaderBzB2.Admissible` (on `Q^± · ofReal (1/(1+G))`);
* `gainLossInt` : `ReaderBzB2.GainLossInt FB T` (from the frozen `StrongEarly T F`).
-/

noncomputable section

namespace ClosureBz.B2Coll

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness
open scoped ENNReal RealInnerProductSpace

theorem Ωμ_eq : ReaderBzB2.Ωμ = ReaderBzC.μΩ := rfl

theorem M_eq (v : Velocity) : ReaderBzB2.M v = maxwellian v := rfl

/-- Reader B2's gain of `FB` at `(t, x, v)` is the `ℝ≥0∞` gain of `Ft` at `(t, liftP (x, v))`. -/
theorem Qplus_eq (Ft : Evolution) (t : ℝ) (x : ReaderBzB2.Sp) (v : ReaderBzB2.Vel) :
    ReaderBzB2.Qplus (ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
      Ft t (ClosureBz.Torus.liftP p)) t x) v = ClosureBz.CollA.gainK Ft (t, ClosureBz.Torus.liftP (x, v)) :=
  rfl

/-- Reader B2's loss of `FB` at `(t, x, v)` is the `ℝ≥0∞` loss of `Ft` at `(t, liftP (x, v))`. -/
theorem Qminus_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ) (x : ReaderBzB2.Sp) (v : ReaderBzB2.Vel) :
    ReaderBzB2.Qminus (ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
      Ft t (ClosureBz.Torus.liftP p)) t x) v = ClosureBz.CollA.lossK Ft (t, ClosureBz.Torus.liftP (x, v)) := by
  rw [← ClosureBz.CollA.lossQ_eq_lossK hFm hF0 t (x, v)]
  unfold ReaderBzB2.Qminus ReaderBzB2.nu ReaderBzC.lossQ
  congr 2
  refine lintegral_congr fun w => ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  rfl

theorem weight_eq {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) (t : ℝ) (x : ReaderBzB2.Sp)
    (v : ReaderBzB2.Vel) (Q : ℝ≥0∞) :
    Q * ENNReal.ofReal (1 / (1 + (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
      Ft t (ClosureBz.Torus.liftP p)) t (x, v) / ReaderBzB2.M v)) =
      Q / (1 + ENNReal.ofReal (relativeDensity Ft t (ClosureBz.Torus.liftP (x, v)))) := by
  have hG := ClosureBz.CollA.relativeDensity_nonneg hF0 t (ClosureBz.Torus.liftP (x, v))
  have h : (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) t (x, v) /
      ReaderBzB2.M v = relativeDensity Ft t (ClosureBz.Torus.liftP (x, v)) := rfl
  rw [h, ClosureBz.CollA.ofReal_div_one_add hG, ENNReal.ofReal_one, one_div, div_eq_mul_inv]

theorem gainW_eq {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) (q : ℝ × ReaderBzB2.Ph) :
    ReaderBzB2.gainW (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q =
      (fun p : SpaceTimePhase => ClosureBz.CollA.gainK Ft p /
        (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2))) (q.1, ClosureBz.Torus.liftP q.2) := by
  obtain ⟨t, x, v⟩ := q
  unfold ReaderBzB2.gainW
  rw [Qplus_eq, weight_eq hF0]

theorem lossW_eq {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hF0 : ∀ t z, 0 ≤ Ft t z) (q : ℝ × ReaderBzB2.Ph) :
    ReaderBzB2.lossW (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q =
      (fun p : SpaceTimePhase => ClosureBz.CollA.lossK Ft p /
        (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2))) (q.1, ClosureBz.Torus.liftP q.2) := by
  obtain ⟨t, x, v⟩ := q
  unfold ReaderBzB2.lossW
  rw [Qminus_eq hFm hF0, weight_eq hF0]

lemma measurable_liftST :
    Measurable fun q : ℝ × ReaderBzB2.Ph => (q.1, ClosureBz.Torus.liftP q.2) :=
  measurable_fst.prodMk (ClosureBz.Torus.measurable_liftP.comp measurable_snd)

/-! ### Target 1: conjunct (ii) of `ReaderBzB2.Admissible` -/

theorem collision_integrable {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ T : ℝ, 0 ≤ T →
      AEMeasurable (ReaderBzB2.gainW (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
          Ft t (ClosureBz.Torus.liftP p))) ((volume.restrict (Icc 0 T)).prod ReaderBzB2.Ωμ) ∧
      (∫⁻ p, ReaderBzB2.gainW (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
          Ft t (ClosureBz.Torus.liftP p)) p
        ∂((volume.restrict (Icc 0 T)).prod ReaderBzB2.Ωμ)) < ⊤ ∧
      AEMeasurable (ReaderBzB2.lossW (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
          Ft t (ClosureBz.Torus.liftP p))) ((volume.restrict (Icc 0 T)).prod ReaderBzB2.Ωμ) ∧
      (∫⁻ p, ReaderBzB2.lossW (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
          Ft t (ClosureBz.Torus.liftP p)) p
        ∂((volume.restrict (Icc 0 T)).prod ReaderBzB2.Ωμ)) < ⊤ := by
  intro T hT
  have hrd := ClosureBz.CollA.measurable_relativeDensity hFm
  have hsl := ClosureBz.CollA.slices_Ft hA hFm hF0 hFe T hT
  have hKg : Measurable fun p : SpaceTimePhase => ClosureBz.CollA.gainK Ft p /
      (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2)) :=
    (ClosureBz.CollA.measurable_gainK hFm).div (measurable_const.add hrd.ennreal_ofReal)
  have hKl : Measurable fun p : SpaceTimePhase => ClosureBz.CollA.lossK Ft p /
      (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2)) :=
    (ClosureBz.CollA.measurable_lossK hFm).div (measurable_const.add hrd.ennreal_ofReal)
  have eg : ReaderBzB2.gainW (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) =
      fun q => (fun p : SpaceTimePhase => ClosureBz.CollA.gainK Ft p /
        (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2))) (q.1, ClosureBz.Torus.liftP q.2) :=
    funext (gainW_eq hF0)
  have el : ReaderBzB2.lossW (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) =
      fun q => (fun p : SpaceTimePhase => ClosureBz.CollA.lossK Ft p /
        (1 + ENNReal.ofReal (relativeDensity Ft p.1 p.2))) (q.1, ClosureBz.Torus.liftP q.2) :=
    funext (lossW_eq hFm hF0)
  rw [eg, el, Ωμ_eq]
  refine ⟨(hKg.comp measurable_liftST).aemeasurable, ?_, (hKl.comp measurable_liftST).aemeasurable, ?_⟩
  · rw [ClosureBz.CollA.lintegral_reader_eq hKg]
    refine ClosureBz.CollA.lintegral_lt_top_of_slices hKg (hA.gain_integrable T hT) ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    rw [hz.1, ← hz.2.2, ClosureBz.CollA.ofReal_div_one_add (ClosureBz.CollA.relativeDensity_nonneg hF0 t z)]
  · rw [ClosureBz.CollA.lintegral_reader_eq hKl]
    refine ClosureBz.CollA.lintegral_lt_top_of_slices hKl (hA.loss_integrable T hT) ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    rw [hz.2.1, ← hz.2.2, ClosureBz.CollA.ofReal_div_one_add (ClosureBz.CollA.relativeDensity_nonneg hF0 t z)]

/-! ### Target 2: `ReaderBzB2.GainLossInt FB T` -/

theorem gainLossInt {f₀ : Density} {F Ft : Evolution} (hA : AdmissibleGlobal f₀ F)
    (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (T : ℝ) (hS : StrongEarly T F) :
    ReaderBzB2.GainLossInt (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) T := by
  have hT : 0 ≤ T := hS.positive_time.le
  have hsl := ClosureBz.CollA.slices_Ft hA hFm hF0 hFe T hT
  have hKg := ClosureBz.CollA.measurable_gainK hFm
  have hKl := ClosureBz.CollA.measurable_lossK hFm
  have eg : (fun q : ℝ × ReaderBzB2.Ph => ReaderBzB2.Qplus (ReaderBzB2.sl
      (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 q.2.1) q.2.2) =
      fun q => ClosureBz.CollA.gainK Ft (q.1, ClosureBz.Torus.liftP q.2) :=
    funext fun q => Qplus_eq Ft q.1 q.2.1 q.2.2
  have el : (fun q : ℝ × ReaderBzB2.Ph => ReaderBzB2.Qminus (ReaderBzB2.sl
      (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)) q.1 q.2.1) q.2.2) =
      fun q => ClosureBz.CollA.lossK Ft (q.1, ClosureBz.Torus.liftP q.2) :=
    funext fun q => Qminus_eq hFm hF0 q.1 q.2.1 q.2.2
  unfold ReaderBzB2.GainLossInt
  simp only []
  rw [eg, el, Ωμ_eq]
  refine ⟨(hKg.comp measurable_liftST).aemeasurable, ?_, (hKl.comp measurable_liftST).aemeasurable, ?_⟩
  · rw [ClosureBz.CollA.lintegral_reader_eq hKg]
    refine ClosureBz.CollA.lintegral_lt_top_of_slices hKg hS.gain_integrable ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    exact hz.1
  · rw [ClosureBz.CollA.lintegral_reader_eq hKl]
    refine ClosureBz.CollA.lintegral_lt_top_of_slices hKl hS.loss_integrable ?_
    filter_upwards [hsl] with t ht
    filter_upwards [ht] with z hz
    exact hz.2.1

end ClosureBz.B2Coll

#print axioms ClosureBz.B2Coll.Ωμ_eq
#print axioms ClosureBz.B2Coll.Qplus_eq
#print axioms ClosureBz.B2Coll.Qminus_eq
#print axioms ClosureBz.B2Coll.collision_integrable
#print axioms ClosureBz.B2Coll.gainLossInt
