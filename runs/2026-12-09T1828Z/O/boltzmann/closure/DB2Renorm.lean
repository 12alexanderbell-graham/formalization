import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces
import Closure.BTest
import Closure.BRenorm
import Closure.B2Head
import Closure.B2Renorm

/-!
# W23 `DB2Renorm` (run 2026-12-09T1828Z, wave 6): reader B2 ⇒ frozen, renormalized fields

Targets (brief `BRIEF_WAVE6.md`, section W23): the `AdmissibleGlobal` fields
`renormalized_integrable` and `renormalized_equation`, verbatim, for
`Fd = fun t z => FB t (repX z.1, z.2)` and `f0d = fun z => F₀ (repX z.1, z.2)`, from
`hAd : ReaderBzB2.Admissible F₀ FB` (the equation needs nothing else; `hD` is not used).

## Plan
0. `Fd_lift`, `f0d_lift`: `Fd t (liftP p) = FB t p` (t ≥ 0) and `f0d (liftP p) = F₀ p`, by `PerX`
   and `Test.periodic_repX` (applied to a time-constant function).
1. `betaOK_of`: a frozen `b : Renormalization` satisfies B2's `BetaOK b.toFun` (same class).
2. `phiB ψ := fun t x v => ψ.toFun t (piX x) v`; `testOK_of`: `TestOK (phiB ψ)` (smoothness from
   `ψ.regular` composed with `toLp`, periodicity `B2Head.piX_add_single`, `T := R + 1`).
   `transport_phiB`: for `x ∈ cube`, `ψ.transportDerivative t (piX x, v) = ReaderBzC.Dt (phiB ψ) t x v`
   (chain rule, as `Test.transport_aux` without the time cutoff; `torusRepresentative (piX x) = toLp x`).
3. `Ft := fun t z => max (Fd t z) 0`: jointly measurable, nonnegative everywhere, `= Fd t` for t ≥ 0.
   B2's bulk for `FB` at `(t,(x,v))` (t ≥ 0) equals `B2Renorm.bulkB2 Ft b φ` there (slices agree by
   step 0), which `B2Renorm.bulk_eq` identifies with `renormalizedIntegrand Ft b ψ (t, liftP (x,v))`.
   Hence a.e. on `(vol|Ici 0) × μΩ` (`bulkF_ae_eq`).
4. `renormalizedIntegrand Ft = renormalizedIntegrand Fd` on `nonnegativeTimes`, and the former is
   measurable (`B2Renorm.measurable_renorm_Ft'`).
5. B2's renormalized clause (with `Ioi 0` ↦ `Ici 0`, `Ωμ = μΩ`) transports along
   `Torus.measurePreserving_liftST` (`MeasurePreserving.integrable_comp`, `integral_map`).
   The initial term is `Torus.integral_liftP` of the frozen one (step 0).
-/

noncomputable section

namespace ClosureBz.DB2Renorm

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness ClosureBz.Torus
open scoped ENNReal Topology

/-! ### The descended objects -/

abbrev Fd (FB : ℝ → ReaderBzB2.Ph → ℝ) : Evolution :=
  fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)

abbrev f0d (F₀ : ReaderBzB2.Ph → ℝ) : Density :=
  fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2)

theorem periodic_lift {g : ReaderBzB2.Ph → ℝ}
    (hp : ReaderBzB2.PerX (fun x => (fun v => g (x, v)))) (p : ReaderBzB2.Ph) :
    g (repX (piX p.1), p.2) = g p := by
  have h := Test.periodic_repX (φ := fun (_ : ℝ) x v => g (x, v))
    (fun _ x v i => congrFun (hp x i) v) 0 p.1 p.2
  exact h

theorem Fd_lift {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (p : ReaderBzB2.Ph) :
    Fd FB t (liftP p) = FB t p :=
  periodic_lift (hAd.2.2.1 t ht) p

theorem f0d_lift {F₀ : ReaderBzB2.Ph → ℝ} (hD : ReaderBzB2.DatumOK F₀) (p : ReaderBzB2.Ph) :
    f0d F₀ (liftP p) = F₀ p :=
  periodic_lift hD.2.2.1 p

/-! ### Step 1: renormalizations -/

theorem betaOK_of (b : Renormalization) : ReaderBzB2.BetaOK b.toFun := by
  obtain ⟨C, -, hC⟩ := b.derivative_bound
  exact ⟨b.regular, b.at_zero, C, fun z hz => hC z (mem_Ici.2 hz)⟩

/-! ### Step 2: tests -/

/-- Reader B2's test obtained from a frozen kinetic test. -/
def phiB (ψ : KineticTest) : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ :=
  fun t x v => ψ.toFun t (piX x) v

theorem testOK_of (ψ : KineticTest) : ReaderBzB2.TestOK (phiB ψ) := by
  obtain ⟨R, hR0, hR⟩ := ψ.compact_time_velocity
  refine ⟨?_, fun t x i => ?_, ⟨R + 1, fun t x v h => ?_⟩, ⟨R, fun t x v h => ?_⟩⟩
  · have h := ψ.regular.comp (contDiff_fst.prodMk
      ((PiLp.contDiff_toLp.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ReaderBzB2.Sp × ReaderBzB2.Vel =>
        ((p.1, WithLp.toLp 2 p.2.1, p.2.2) : LiftedSpaceTimePhase)))
    exact h
  · funext v
    show ψ.toFun t (piX (x + Pi.single i 1)) v = ψ.toFun t (piX x) v
    rw [B2Head.piX_add_single]
  · exact hR t _ v (Or.inl (lt_of_lt_of_le (by linarith) (h.trans (le_abs_self t))))
  · exact hR t _ v (Or.inr h)

theorem transport_phiB (ψ : KineticTest) (t : ℝ) {x : ReaderBzC.Xs} (hx : x ∈ ReaderBzC.cube)
    (v : ReaderBzC.Vel) :
    ψ.transportDerivative t (piX x, v) = ReaderBzC.Dt (phiB ψ) t x v := by
  set H : LiftedSpaceTimePhase → ℝ := fun p => ψ.toFun p.1 (torusProjection p.2.1) p.2.2 with hHdef
  have hrep : torusRepresentative (piX x) = WithLp.toLp 2 x := by
    rw [torusRepresentative_eq, repX_piX hx]
  show fderiv ℝ H (t, torusRepresentative (piX x), v) (1, v, 0) = _
  rw [hrep]
  have hHd : Differentiable ℝ H := ψ.regular.differentiable (by simp)
  set H' := fderiv ℝ H (t, WithLp.toLp 2 x, v) with hH'def
  have hH : HasFDerivAt H H' (t, WithLp.toLp 2 x, v) := (hHd _).hasFDerivAt
  have h1 : HasDerivAt (fun s => phiB ψ s x v) (H' (1, 0, 0)) t := by
    have hγ : HasDerivAt (fun s : ℝ => ((s, WithLp.toLp 2 x, v) : LiftedSpaceTimePhase))
        (1, 0, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    exact hH.comp_hasDerivAt t hγ
  let D : ReaderBzC.Xs →L[ℝ] LiftedSpaceTimePhase :=
    (0 : ReaderBzC.Xs →L[ℝ] ℝ).prod
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.prod 0)
  have h2 : HasFDerivAt (fun y : ReaderBzC.Xs => phiB ψ t y v) (H'.comp D) x := by
    have hγ : HasFDerivAt (fun y : ReaderBzC.Xs =>
        ((t, WithLp.toLp 2 y, v) : LiftedSpaceTimePhase)) D x :=
      (hasFDerivAt_const t x).prodMk
        ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 x).prodMk (hasFDerivAt_const v x))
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

/-! ### Step 3: the bulk integrand -/

/-- Reader B2's bulk integrand for `FB`, `β`, `φ` (the `let integrand` of `Admissible`). -/
def bulkF (FB : ℝ → ReaderBzB2.Ph → ℝ) (β : ℝ → ℝ) (φ : ℝ → ReaderBzB2.Sp → ReaderBzB2.Vel → ℝ) :
    ℝ × ReaderBzB2.Ph → ℝ := fun p =>
  ReaderBzB2.M p.2.2 * β (FB p.1 p.2 / ReaderBzB2.M p.2.2) *
      (deriv (fun s => φ s p.2.1 p.2.2) p.1 +
        fderiv ℝ (fun y => φ p.1 y p.2.2) p.2.1 (fun i => p.2.2 i)) +
    derivWithin β (Ici 0) (FB p.1 p.2 / ReaderBzB2.M p.2.2) *
      ReaderBzB2.Qreal (ReaderBzB2.sl FB p.1 p.2.1) p.2.2 * φ p.1 p.2.1 p.2.2

/-- A nonnegative, jointly measurable version of `Fd`, equal to it at every `t ≥ 0`. -/
def Ft (FB : ℝ → ReaderBzB2.Ph → ℝ) : Evolution := fun t z => max (Fd FB t z) 0

theorem measurable_Ft {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) : Measurable (Function.uncurry (Ft FB)) := by
  have h : Measurable (fun p : ℝ × Phase => FB p.1 (repX p.2.1, p.2.2)) :=
    hAd.1.comp (measurable_fst.prodMk
      ((measurable_repX.comp measurable_snd.fst).prodMk measurable_snd.snd))
  exact h.max measurable_const

theorem Ft_nonneg (FB : ℝ → ReaderBzB2.Ph → ℝ) (t : ℝ) (z : Phase) : 0 ≤ Ft FB t z :=
  le_max_right _ _

theorem Ft_eq {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) : Ft FB t = Fd FB t :=
  funext fun _ => max_eq_left (hAd.2.1 t ht _)

theorem Ft_lift {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) {t : ℝ} (ht : 0 ≤ t) (p : ReaderBzB2.Ph) :
    Ft FB t (liftP p) = FB t p := by
  rw [Ft_eq hAd ht, Fd_lift hAd ht]

theorem bulkF_eq {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) (b : Renormalization) (ψ : KineticTest)
    {t : ℝ} (ht : 0 ≤ t) {x : ReaderBzB2.Sp} (hx : x ∈ ReaderBzC.cube) (v : ReaderBzB2.Vel) :
    bulkF FB b.toFun (phiB ψ) (t, (x, v)) =
      renormalizedIntegrand (Ft FB) b ψ (t, liftP (x, v)) := by
  have hsl : ReaderBzB2.sl FB t x =
      ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft FB t (liftP p)) t x := by
    funext w
    exact (Ft_lift hAd ht (x, w)).symm
  have hpt : FB t (x, v) = Ft FB t (liftP (x, v)) := (Ft_lift hAd ht (x, v)).symm
  have hB := B2Renorm.bulk_eq (measurable_Ft hAd) (Ft_nonneg FB) (phiB ψ) ψ
    (fun _ _ _ _ => rfl) (fun s hs y hy w => transport_phiB ψ s hy w) b ht hx v
  rw [← hB]
  show ReaderBzB2.M v * b.toFun (FB t (x, v) / ReaderBzB2.M v) *
        (deriv (fun s => phiB ψ s x v) t + fderiv ℝ (fun y => phiB ψ t y v) x (fun i => v i)) +
      derivWithin b.toFun (Ici 0) (FB t (x, v) / ReaderBzB2.M v) *
        ReaderBzB2.Qreal (ReaderBzB2.sl FB t x) v * phiB ψ t x v =
    ReaderBzB2.M v * b.toFun (Ft FB t (liftP (x, v)) / ReaderBzB2.M v) *
        (deriv (fun s => phiB ψ s x v) t + fderiv ℝ (fun y => phiB ψ t y v) x (fun i => v i)) +
      derivWithin b.toFun (Ici 0) (Ft FB t (liftP (x, v)) / ReaderBzB2.M v) *
        ReaderBzB2.Qreal (ReaderBzB2.sl (fun (t : ℝ) (p : ReaderBzB2.Ph) =>
          Ft FB t (liftP p)) t x) v * phiB ψ t x v
  rw [hsl, hpt]

theorem bulkF_ae_eq {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) (b : Renormalization) (ψ : KineticTest) :
    bulkF FB b.toFun (phiB ψ) =ᵐ[((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ]
      fun s => renormalizedIntegrand (Ft FB) b ψ (s.1, liftP s.2) := by
  have h1 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ),
      s.1 ∈ Ici (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  have h2 : ∀ᵐ s ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ),
      s.2.1 ∈ ReaderBzC.cube :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae Torus.ae_mem_cube)
  filter_upwards [h1, h2] with s hs1 hs2
  obtain ⟨t, x, v⟩ := s
  exact bulkF_eq hAd b ψ hs1 hs2 v

/-! ### Step 4: the frozen integrand on nonnegative times -/

theorem renorm_Ft_ae_eq {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) (b : Renormalization) (ψ : KineticTest) :
    renormalizedIntegrand (Ft FB) b ψ
      =ᵐ[(volume : Measure SpaceTimePhase).restrict nonnegativeTimes]
        renormalizedIntegrand (Fd FB) b ψ := by
  rw [Filter.EventuallyEq, ae_restrict_iff' (show MeasurableSet nonnegativeTimes from
      measurableSet_Ici.prod MeasurableSet.univ)]
  refine Eventually.of_forall fun p hp => ?_
  obtain ⟨t, z⟩ := p
  have ht : 0 ≤ t := hp.1
  simp only [renormalizedIntegrand, relativeDensity]
  rw [Ft_eq hAd ht]

/-! ### Step 5: the two fields -/

theorem clause_of {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) (b : Renormalization) (ψ : KineticTest) :
    Integrable (bulkF FB b.toFun (phiB ψ))
        (((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) ∧
      (∫ p, bulkF FB b.toFun (phiB ψ) p
          ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) +
        (∫ p, ReaderBzB2.M p.2 * b.toFun (F₀ p / ReaderBzB2.M p.2) * phiB ψ 0 p.1 p.2
          ∂(ReaderBzC.μΩ)) = 0 := by
  have h := hAd.2.2.2.2.2.2.2.2.1 b.toFun (betaOK_of b) (phiB ψ) (testOK_of ψ)
  have hμ : ((volume : Measure ℝ).restrict (Ioi 0)).prod ReaderBzB2.Ωμ =
      ((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ := by
    rw [B2Renorm.restrict_Ioi_eq, B2Renorm.Ωμ_eq]
  rw [← hμ, ← B2Renorm.Ωμ_eq]
  exact h

theorem renormalized_integrable {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ β φ, IntegrableOn
      (renormalizedIntegrand
        (fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)) β φ)
      nonnegativeTimes := by
  intro b ψ
  have hRE := clause_of hAd b ψ
  have hae := bulkF_ae_eq hAd b ψ
  have hmeas := B2Renorm.measurable_renorm_Ft' (measurable_Ft hAd) (Ft_nonneg FB) b ψ
  have hmp := Torus.measurePreserving_liftST
  have hint : Integrable (renormalizedIntegrand (Ft FB) b ψ)
      ((volume : Measure SpaceTimePhase).restrict nonnegativeTimes) :=
    (hmp.integrable_comp hmeas.aestronglyMeasurable).1 (hRE.1.congr hae)
  exact hint.congr (renorm_Ft_ae_eq hAd b ψ)

theorem renormalized_equation {F₀ : ReaderBzB2.Ph → ℝ} {FB : ℝ → ReaderBzB2.Ph → ℝ}
    (hAd : ReaderBzB2.Admissible F₀ FB) :
    ∀ β : Renormalization, ∀ φ : KineticTest,
      (∫ p in nonnegativeTimes, renormalizedIntegrand
          (fun (t : ℝ) (z : Phase) => FB t (ClosureBz.Torus.repX z.1, z.2)) β φ p) +
        (∫ z, maxwellian z.2 *
          β.toFun ((fun (z : Phase) => F₀ (ClosureBz.Torus.repX z.1, z.2)) z / maxwellian z.2) *
            φ.toFun 0 z.1 z.2) = 0 := by
  intro b ψ
  have hRE := clause_of hAd b ψ
  have hae := bulkF_ae_eq hAd b ψ
  have hmeas := B2Renorm.measurable_renorm_Ft' (measurable_Ft hAd) (Ft_nonneg FB) b ψ
  have hmp := Torus.measurePreserving_liftST
  have hbulk : (∫ p in nonnegativeTimes, renormalizedIntegrand (Fd FB) b ψ p) =
      ∫ p, bulkF FB b.toFun (phiB ψ) p
        ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) := by
    calc _ = ∫ p in nonnegativeTimes, renormalizedIntegrand (Ft FB) b ψ p :=
          integral_congr_ae (renorm_Ft_ae_eq hAd b ψ).symm
      _ = ∫ p, renormalizedIntegrand (Ft FB) b ψ p
            ∂(Measure.map (fun q : ℝ × (ReaderBzC.Xs × ReaderBzC.Vel) => (q.1, liftP q.2))
              (((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) := by
          rw [hmp.map_eq]
      _ = ∫ s, renormalizedIntegrand (Ft FB) b ψ (s.1, liftP s.2)
            ∂(((volume : Measure ℝ).restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ) :=
          integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable
      _ = _ := (integral_congr_ae hae).symm
  have hinit : (∫ z, maxwellian z.2 * b.toFun (f0d F₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2) =
      ∫ p, ReaderBzB2.M p.2 * b.toFun (F₀ p / ReaderBzB2.M p.2) * phiB ψ 0 p.1 p.2
        ∂(ReaderBzC.μΩ) := by
    rw [← Torus.integral_liftP]
    have hc : ∀ᵐ p ∂(ReaderBzC.μΩ), p.1 ∈ ReaderBzC.cube :=
      Measure.quasiMeasurePreserving_fst.ae Torus.ae_mem_cube
    refine integral_congr_ae ?_
    filter_upwards [hc] with p hp
    obtain ⟨x, v⟩ := p
    show maxwellian v * b.toFun (F₀ (repX (piX x), v) / maxwellian v) * ψ.toFun 0 (piX x) v =
      ReaderBzB2.M v * b.toFun (F₀ (x, v) / ReaderBzB2.M v) * ψ.toFun 0 (piX x) v
    rw [repX_piX hp]
    rfl
  show (∫ p in nonnegativeTimes, renormalizedIntegrand (Fd FB) b ψ p) +
    (∫ z, maxwellian z.2 * b.toFun (f0d F₀ z / maxwellian z.2) * ψ.toFun 0 z.1 z.2) = 0
  rw [hbulk, hinit]
  exact hRE.2

end ClosureBz.DB2Renorm

#print axioms ClosureBz.DB2Renorm.Fd_lift
#print axioms ClosureBz.DB2Renorm.f0d_lift
#print axioms ClosureBz.DB2Renorm.betaOK_of
#print axioms ClosureBz.DB2Renorm.testOK_of
#print axioms ClosureBz.DB2Renorm.transport_phiB
#print axioms ClosureBz.DB2Renorm.bulkF_eq
#print axioms ClosureBz.DB2Renorm.renormalized_integrable
#print axioms ClosureBz.DB2Renorm.renormalized_equation
