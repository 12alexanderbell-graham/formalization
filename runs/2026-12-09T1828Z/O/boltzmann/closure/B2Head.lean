import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannB2
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces

/-! W17 `B2Head` (run 2026-12-09T1828Z, wave 5): for reader B2 (`Readings.BoltzmannB2`),
`Ωμ_eq` (`ReaderBzB2.Ωμ = ReaderBzC.μΩ`), `ReaderBzB2.DatumOK F0B`, conjuncts 1-7 of
`ReaderBzB2.Admissible F0B FB` (measurability, nonnegativity, periodicity, integrable slices,
initial condition, weak continuity, moment bound), distinctness, and
`ReaderBzB2.StrongL1On FB T`, for `FB := fun t p => Ft t (liftP p)` and
`F0B := fun p => g₀ (liftP p)`, where `Ft` is a good representative of a frozen solution
(hypotheses `hFm`, `hF0`, `hFe`) and `g₀` a good representative of the frozen datum
(`hgm`, `hg0`, `hgR`, `hgf`). Proofs follow `Closure.BClauseA`, transported along `Ωμ_eq`. -/

noncomputable section

open MeasureTheory Set Filter Topology OAI.BoltzmannNonuniqueness
open scoped ENNReal

namespace ClosureBz.B2Head

open ClosureBz.Torus ClosureBz.Pieces

/-- Reader B2's measure on `Ω` is reader C's. -/
theorem Ωμ_eq : ReaderBzB2.Ωμ = ReaderBzC.μΩ := rfl

/-- Reader B2's solution built from a representative `Ft`; unfolds to the brief's lambda by `rfl`. -/
abbrev FB (Ft : Evolution) : ℝ → ReaderBzB2.Ph → ℝ :=
  fun (t : ℝ) (p : ReaderBzB2.Ph) => Ft t (ClosureBz.Torus.liftP p)

/-- Reader B2's datum built from a representative `g₀`; unfolds to the brief's lambda by `rfl`. -/
abbrev F0B (g₀ : Density) : ReaderBzB2.Ph → ℝ :=
  fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p)

example (Ft : Evolution) : FB Ft = fun (t : ℝ) (p : ReaderBzB2.Ph) =>
    Ft t (ClosureBz.Torus.liftP p) := rfl
example (g₀ : Density) : F0B g₀ = fun (p : ReaderBzB2.Ph) => g₀ (ClosureBz.Torus.liftP p) := rfl

lemma measurable_slice {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (t : ℝ) :
    Measurable (Ft t) :=
  hFm.comp measurable_prodMk_left

/-- `piX` is invariant under integer translations of a coordinate. -/
theorem piX_add_single (x : ReaderBzB2.Sp) (i : Fin 3) :
    piX (x + Pi.single i 1) = piX x := by
  funext j
  simp only [piX, Pi.add_apply]
  by_cases h : j = i
  · subst h
    simp only [Pi.single_eq_same]
    exact AddCircle.coe_add_period (1 : ℝ) (x j)
  · simp [Pi.single_eq_of_ne h]

/-- Every function of `liftP` is periodic in `x`. -/
theorem perX_liftP {α : Type*} (f : Phase → α) :
    ReaderBzB2.PerX (fun x => fun v => f (liftP (x, v))) := by
  intro x i
  funext v
  simp only [liftP, piX_add_single]

lemma lintegral_moment_eq {f : Density} (hf0 : ∀ z, 0 ≤ f z) :
    (∫⁻ p, ENNReal.ofReal (f (liftP p) * (1 + ‖p.2‖ ^ 2 + |Real.log (f (liftP p))|))
        ∂(ReaderBzB2.Ωμ)) =
      ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|) := by
  rw [Ωμ_eq, ← lintegral_liftP (fun z => ENNReal.ofReal (f z) *
    ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f z)|))]
  refine lintegral_congr fun p => ?_
  exact ENNReal.ofReal_mul (hf0 _)

/-! ### `DatumOK` -/

/-- `ReaderBzB2.DatumOK F0B`. -/
theorem datumOK {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {g₀ : Density} (hgm : Measurable g₀) (hg0 : ∀ z, 0 ≤ g₀ z)
    (hgR : ∃ R, ∀ z : Phase, R < ‖z.2‖ → g₀ z = 0) (hgf : g₀ =ᵐ[volume] f₀) :
    ReaderBzB2.DatumOK (F0B g₀) := by
  refine ⟨hgm.comp measurable_liftP, fun p => hg0 _, perX_liftP g₀, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hgR
    exact ⟨R, fun x v hv => hR (liftP (x, v)) hv⟩
  · calc (∫⁻ p, ENNReal.ofReal (F0B g₀ p * (1 + ‖p.2‖ ^ 2 + |Real.log (F0B g₀ p)|))
          ∂(ReaderBzB2.Ωμ))
        = ∫⁻ z, ENNReal.ofReal (g₀ z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (g₀ z)|) := lintegral_moment_eq hg0
      _ = ∫⁻ z, ENNReal.ofReal (f₀ z) *
            ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (f₀ z)|) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hgf] with z hz
          rw [hz]
      _ < ⊤ := lintegral_moment_lt_top hA.datum

/-! ### `Admissible`, conjuncts 1-7 -/

/-- Conjunct 1: joint measurability. -/
theorem clause_measurable {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) :
    Measurable (fun p : ℝ × ReaderBzB2.Ph => FB Ft p.1 p.2) :=
  hFm.comp (measurable_fst.prodMk (measurable_liftP.comp measurable_snd))

/-- Conjunct 2: nonnegativity for `t ≥ 0`. -/
theorem clause_nonneg {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) :
    ∀ t, 0 ≤ t → ∀ p, 0 ≤ FB Ft t p :=
  fun t _ _ => hF0 t _

/-- Conjunct 3: periodicity for `t ≥ 0`. -/
theorem clause_periodic (Ft : Evolution) :
    ∀ t, 0 ≤ t → ReaderBzB2.PerX (fun x => (fun v => FB Ft t (x, v))) :=
  fun t _ => perX_liftP (Ft t)

/-- Conjunct 4: integrable slices. -/
theorem clause_integrable {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ t, 0 ≤ t → Integrable (FB Ft t) ReaderBzB2.Ωμ := by
  intro t ht
  rw [Ωμ_eq]
  exact (integrable_liftP_iff (Ft t)).2
    ((integrable_of_datum (hA.finite_each_time t ht)).congr (hFe t ht).symm)

/-- Conjunct 5: the initial condition. -/
theorem clause_initial {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    FB Ft 0 =ᵐ[ReaderBzB2.Ωμ] F0B g₀ := by
  rw [Ωμ_eq]
  exact (ae_eq_liftP_iff (Ft 0) g₀).2 ((hFe 0 le_rfl).trans (hA.initial.trans hgf.symm))

/-- Conjunct 6: weak continuity against bounded measurable functions. -/
theorem clause_weak {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ ψ : ReaderBzB2.Ph → ℝ, Measurable ψ → (∃ C, ∀ p, |ψ p| ≤ C) →
      ContinuousOn (fun t => ∫ p, FB Ft t p * ψ p ∂(ReaderBzB2.Ωμ)) (Ici 0) := by
  intro g hg hC
  obtain ⟨C, hC⟩ := hC
  have hcont := hA.weak_continuity (fun z => g (lowerP z)) (hg.comp measurable_lowerP)
    ⟨C, fun z => hC _⟩
  refine hcont.congr fun t ht => ?_
  have ht' : 0 ≤ t := ht
  rw [Ωμ_eq]
  calc (∫ p, FB Ft t p * g p ∂(ReaderBzC.μΩ))
      = ∫ p, Ft t (liftP p) * g (lowerP (liftP p)) ∂(ReaderBzC.μΩ) := by
        refine integral_congr_ae ?_
        filter_upwards [lowerP_liftP_ae] with p hp
        rw [hp]
    _ = ∫ z, Ft t z * g (lowerP z) := integral_liftP (fun z => Ft t z * g (lowerP z))
    _ = ∫ z, F t z * g (lowerP z) := by
        refine integral_congr_ae ?_
        filter_upwards [hFe t ht'] with z hz
        rw [hz]

/-- Conjunct 7: the moment bound on bounded intervals, with an `NNReal` constant. -/
theorem clause_moment {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hF0 : ∀ t z, 0 ≤ Ft t z) (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) :
    ∀ T : ℝ, 0 ≤ T → ∃ C : NNReal, ∀ t ∈ Icc 0 T,
      ∫⁻ p, ENNReal.ofReal (FB Ft t p * (1 + ‖p.2‖ ^ 2 + |Real.log (FB Ft t p)|))
        ∂(ReaderBzB2.Ωμ) ≤ C := by
  intro T hT
  obtain ⟨C, hC⟩ := hA.uniform_moment T hT
  refine ⟨C.toNNReal, fun t ht => ?_⟩
  calc (∫⁻ p, ENNReal.ofReal (FB Ft t p * (1 + ‖p.2‖ ^ 2 + |Real.log (FB Ft t p)|))
          ∂(ReaderBzB2.Ωμ))
      = ∫⁻ z, ENNReal.ofReal (Ft t z) *
          ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (Ft t z)|) := lintegral_moment_eq (hF0 t)
    _ = ∫⁻ z, ENNReal.ofReal (F t z) *
          ENNReal.ofReal (1 + ‖z.2‖ ^ 2 + |Real.log (F t z)|) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hFe t ht.1] with z hz
        rw [hz]
    _ = ENNReal.ofReal (∫ z, entropyMoment (F t) z) :=
        (ofReal_moment (hA.finite_each_time t ht.1)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC t ht)
    _ = ((C.toNNReal : NNReal) : ℝ≥0∞) := rfl

/-- Conjuncts 1-7 of `ReaderBzB2.Admissible F0B FB`, in the order and form of the definition. -/
theorem admissible_head {f₀ : Density} {F : Evolution} (hA : AdmissibleGlobal f₀ F)
    {Ft : Evolution} (hFm : Measurable (Function.uncurry Ft)) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    {g₀ : Density} (hgf : g₀ =ᵐ[volume] f₀) :
    Measurable (fun p : ℝ × ReaderBzB2.Ph => FB Ft p.1 p.2) ∧
    (∀ t, 0 ≤ t → ∀ p, 0 ≤ FB Ft t p) ∧
    (∀ t, 0 ≤ t → ReaderBzB2.PerX (fun x => (fun v => FB Ft t (x, v)))) ∧
    (∀ t, 0 ≤ t → Integrable (FB Ft t) ReaderBzB2.Ωμ) ∧
    (FB Ft 0 =ᵐ[ReaderBzB2.Ωμ] F0B g₀) ∧
    (∀ ψ : ReaderBzB2.Ph → ℝ, Measurable ψ → (∃ C, ∀ p, |ψ p| ≤ C) →
        ContinuousOn (fun t => ∫ p, FB Ft t p * ψ p ∂(ReaderBzB2.Ωμ)) (Ici 0)) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ C : NNReal, ∀ t ∈ Icc 0 T,
        ∫⁻ p, ENNReal.ofReal (FB Ft t p * (1 + ‖p.2‖ ^ 2 + |Real.log (FB Ft t p)|))
          ∂(ReaderBzB2.Ωμ) ≤ C) :=
  ⟨clause_measurable hFm, clause_nonneg hF0, clause_periodic Ft, clause_integrable hA hFe,
    clause_initial hA hFe hgf, clause_weak hA hFe, clause_moment hA hF0 hFe⟩

/-- Fit check: the conclusion of `admissible_head` is, term for term, the first seven conjuncts
of `ReaderBzB2.Admissible (F0B g₀) (FB Ft)`. -/
example (Ft : Evolution) (g₀ : Density) (h : ReaderBzB2.Admissible (F0B g₀) (FB Ft)) :
    Measurable (fun p : ℝ × ReaderBzB2.Ph => FB Ft p.1 p.2) ∧
    (∀ t, 0 ≤ t → ∀ p, 0 ≤ FB Ft t p) ∧
    (∀ t, 0 ≤ t → ReaderBzB2.PerX (fun x => (fun v => FB Ft t (x, v)))) ∧
    (∀ t, 0 ≤ t → Integrable (FB Ft t) ReaderBzB2.Ωμ) ∧
    (FB Ft 0 =ᵐ[ReaderBzB2.Ωμ] F0B g₀) ∧
    (∀ ψ : ReaderBzB2.Ph → ℝ, Measurable ψ → (∃ C, ∀ p, |ψ p| ≤ C) →
        ContinuousOn (fun t => ∫ p, FB Ft t p * ψ p ∂(ReaderBzB2.Ωμ)) (Ici 0)) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ C : NNReal, ∀ t ∈ Icc 0 T,
        ∫⁻ p, ENNReal.ofReal (FB Ft t p * (1 + ‖p.2‖ ^ 2 + |Real.log (FB Ft t p)|))
          ∂(ReaderBzB2.Ωμ) ≤ C) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Fit check in the other direction: the seven head conjuncts plus the remaining ones rebuild
`ReaderBzB2.Admissible` with an anonymous constructor. -/
example (Ft : Evolution) (g₀ : Density) (h : ReaderBzB2.Admissible (F0B g₀) (FB Ft)) :
    ReaderBzB2.Admissible (F0B g₀) (FB Ft) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, rest⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, rest⟩

/-! ### Distinctness and strong continuity -/

/-- Two frozen solutions distinct at some time of `[0,T]` give reader-B2 solutions distinct at
some time `t ≥ 0`. -/
theorem distinct {F G Ft Gt : Evolution}
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hGe : ∀ t, 0 ≤ t → Gt t =ᵐ[volume] G t)
    (T : ℝ) (h : ∃ t ∈ Icc 0 T, ¬ (F t =ᵐ[volume] G t)) :
    ∃ t, 0 ≤ t ∧ ¬ (FB Ft t =ᵐ[ReaderBzB2.Ωμ] FB Gt t) := by
  obtain ⟨t, ht, hne⟩ := h
  refine ⟨t, ht.1, fun he => hne ?_⟩
  rw [Ωμ_eq] at he
  have h' : Ft t =ᵐ[volume] Gt t := (ae_eq_liftP_iff (Ft t) (Gt t)).1 he
  exact (hFe t ht.1).symm.trans (h'.trans (hGe t ht.1))

/-- `StrongEarly T F` gives reader B2's strong `L¹` continuity on `[0,T]`. -/
theorem strong {F Ft : Evolution} (hFm : Measurable (Function.uncurry Ft))
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t)
    (T : ℝ) (hS : StrongEarly T F) : ReaderBzB2.StrongL1On (FB Ft) T := by
  intro s hs
  have key : ∀ t, 0 ≤ t →
      eLpNorm (fun z => F t z - F s z) 1 volume =
        ∫⁻ p, ENNReal.ofReal |FB Ft t p - FB Ft s p| ∂(ReaderBzB2.Ωμ) := by
    intro t ht
    have hae : (fun z => Ft t z - Ft s z) =ᵐ[volume] (fun z => F t z - F s z) := by
      filter_upwards [hFe t ht, hFe s hs.1] with z h1 h2
      rw [h1, h2]
    have hm : Measurable (fun z => Ft t z - Ft s z) :=
      (measurable_slice hFm t).sub (measurable_slice hFm s)
    rw [← eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable, Ωμ_eq]
    simp only [Real.enorm_eq_ofReal_abs]
    exact (lintegral_liftP (fun z => ENNReal.ofReal |Ft t z - Ft s z|)).symm
  refine (hS.strong_continuity s hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact key t ht.1

end ClosureBz.B2Head

#print axioms ClosureBz.B2Head.Ωμ_eq
#print axioms ClosureBz.B2Head.piX_add_single
#print axioms ClosureBz.B2Head.datumOK
#print axioms ClosureBz.B2Head.clause_measurable
#print axioms ClosureBz.B2Head.clause_nonneg
#print axioms ClosureBz.B2Head.clause_periodic
#print axioms ClosureBz.B2Head.clause_integrable
#print axioms ClosureBz.B2Head.clause_initial
#print axioms ClosureBz.B2Head.clause_weak
#print axioms ClosureBz.B2Head.clause_moment
#print axioms ClosureBz.B2Head.admissible_head
#print axioms ClosureBz.B2Head.distinct
#print axioms ClosureBz.B2Head.strong
