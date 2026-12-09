import Mathlib
import ComparatorChallenges.PerceptronFreeEnergy
import Readings.Perceptron

/-!
# Closure P (reader C ⇒ frozen): trial class and entropy

Part of lemma L0 of `runs/2026-12-09T1228Z/O/perceptron/REFEREE.md`: reader C's class `𝒰 ⊆ (ℝ → ℝ)`
and entropy (Lebesgue measure on `Ioo 0 1`, `D_m(t) = ∫_t^1 m`) against the frozen `Trial` on
`Time = unitInterval` and `entropy` (`timeLaw = comap Subtype.val volume`, `tailIntegral` over `Ici t`).

* `toTrial` / `ofTrial` move between the two classes (`ofTrial` extends by `m ∘ projIcc`).
* `entropy_toTrial`, `entropy_ofTrial`: the two entropies agree.
* `entropy_congr_Icc`: reader C's entropy only sees `m` on `[0,1]`.
* `sInf_image_𝒰_eq_iInf_trial`: the shape of reader C's `freeEnergy` equals the shape of the frozen
  `variationalValue`, given that the control values agree along `toTrial`.
-/

noncomputable section

namespace ClosureP

open MeasureTheory Set
open scoped ENNReal
open OAI.SphericalPerceptronFreeEnergy

/-! ## The two trial classes -/

/-- Restriction of a reader-C trial to `[0,1]`. -/
def toTrial (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰) : Trial where
  toFun t := m t
  monotone := fun _ _ h => hm.2.1 (Subtype.mem _) (Subtype.mem _) h
  measurable := hm.1.comp measurable_subtype_coe
  nonneg t := (hm.2.2 t t.2).1
  le_one t := (hm.2.2 t t.2).2

@[simp] lemma toTrial_apply (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰) (t : Time) :
    toTrial m hm t = m t := rfl

/-- Extension of a frozen trial to `ℝ`, constant outside `[0,1]`. -/
def ofTrial (m : Trial) : ℝ → ℝ := fun t => m (Set.projIcc (0 : ℝ) 1 zero_le_one t)

theorem ofTrial_mem (m : Trial) : ofTrial m ∈ ReaderPC.𝒰 := by
  refine ⟨m.measurable.comp continuous_projIcc.measurable, ?_, ?_⟩
  · exact (m.monotone.comp (monotone_projIcc zero_le_one)).monotoneOn _
  · intro t _
    exact ⟨m.nonneg _, m.le_one _⟩

theorem toTrial_ofTrial (m : Trial) : toTrial (ofTrial m) (ofTrial_mem m) = m := by
  obtain ⟨f, h1, h2, h3, h4⟩ := m
  simp only [toTrial]
  congr 1
  funext t
  simp [ofTrial, Set.projIcc_val]

theorem ofTrial_toTrial_eqOn (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰) :
    Set.EqOn (ofTrial (toTrial m hm)) m (Set.Icc 0 1) := by
  intro t ht
  simp [ofTrial, Set.projIcc_of_mem _ ht]

/-! ## Integrals against `timeLaw` -/

lemma lintegral_timeLaw (f : ℝ → ℝ≥0∞) :
    ∫⁻ t : Time, f t ∂timeLaw = ∫⁻ t in Ioo (0 : ℝ) 1, f t := by
  rw [timeLaw, lintegral_subtype_comap measurableSet_Icc]
  exact setLIntegral_congr Ioo_ae_eq_Icc.symm

lemma setIntegral_Ici_timeLaw (g : ℝ → ℝ) (t : Time) :
    ∫ s in Set.Ici t, g s ∂timeLaw = ∫ s in (t : ℝ)..1, g s := by
  have hI : MeasurableSet (Set.Ici t) := measurableSet_Ici
  rw [← integral_indicator hI]
  have : (fun s : Time => (Set.Ici t).indicator (fun s : Time => g s) s)
      = fun s : Time => (Set.Ici (t : ℝ)).indicator g s := by
    funext s
    by_cases h : t ≤ s
    · have h' : (t : ℝ) ≤ s := h
      simp [Set.indicator_of_mem, h, h']
    · have h' : ¬ (t : ℝ) ≤ s := h
      simp [Set.indicator_of_notMem, h, h']
  rw [this, timeLaw, integral_subtype_comap measurableSet_Icc (fun s => (Set.Ici (t : ℝ)).indicator g s),
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    intervalIntegral.integral_of_le t.2.2, ← integral_Icc_eq_integral_Ioc]
  congr 2
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, t.2.1.trans h1, h3⟩

lemma tailIntegral_toTrial (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰) (t : Time) :
    tailIntegral (toTrial m hm) t = ReaderPC.Dm m t := by
  rw [tailIntegral, ReaderPC.Dm]
  exact setIntegral_Ici_timeLaw m t

/-! ## Entropy -/

theorem entropy_toTrial (m : ℝ → ℝ) (hm : m ∈ ReaderPC.𝒰) :
    entropy (toTrial m hm) = ReaderPC.entropy m := by
  rw [entropy, ReaderPC.entropy, div_eq_mul_inv, mul_comm, ← lintegral_timeLaw]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [tailIntegral_toTrial]

theorem entropy_ofTrial (m : Trial) : ReaderPC.entropy (ofTrial m) = entropy m := by
  rw [← entropy_toTrial (ofTrial m) (ofTrial_mem m), toTrial_ofTrial]

theorem entropy_congr_Icc {m m' : ℝ → ℝ} (h : Set.EqOn m m' (Set.Icc 0 1)) :
    ReaderPC.entropy m = ReaderPC.entropy m' := by
  rw [ReaderPC.entropy, ReaderPC.entropy]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have hD : ReaderPC.Dm m t = ReaderPC.Dm m' t := by
    rw [ReaderPC.Dm, ReaderPC.Dm]
    refine intervalIntegral.integral_congr (fun s hs => h ?_)
    rw [Set.uIcc_of_le ht.2.le] at hs
    exact ⟨ht.1.le.trans hs.1, hs.2⟩
  rw [hD]

/-! ## Transfer of the infimum -/

/-- The shape of reader C's `freeEnergy` (an `sInf` over `𝒰`) equals the shape of the frozen
`variationalValue` (an `⨅` over `Trial`), provided the control values agree along `toTrial`. -/
theorem sInf_image_𝒰_eq_iInf_trial (V : Trial → ℝ) (W : (ℝ → ℝ) → ℝ)
    (hVW : ∀ m (hm : m ∈ ReaderPC.𝒰), W m = V (toTrial m hm)) (α : ℝ) :
    sInf ((fun m : ℝ → ℝ => ((α * W m : ℝ) : EReal) + (ReaderPC.entropy m).toEReal) '' ReaderPC.𝒰) =
      ⨅ m : Trial, ((α * V m : ℝ) : EReal) + (entropy m).toEReal := by
  apply le_antisymm
  · refine le_iInf fun m => sInf_le ⟨ofTrial m, ofTrial_mem m, ?_⟩
    simp only
    rw [hVW _ (ofTrial_mem m), toTrial_ofTrial, entropy_ofTrial]
  · refine le_sInf ?_
    rintro _ ⟨m, hm, rfl⟩
    refine iInf_le_of_le (toTrial m hm) (le_of_eq ?_)
    simp only
    rw [hVW m hm, entropy_toTrial]

/-- The transfer lemma instantiated at the two definitions: reader C's `freeEnergy` equals the frozen
`variationalValue` once the control values agree along `toTrial`. -/
theorem freeEnergy_eq_variationalValue {Ωb : Type*} {mΩ : MeasurableSpace Ωb} (PC : Measure Ωb)
    [IsProbabilityMeasure PC] (F : MeasureTheory.Filtration NNReal mΩ) (B : NNReal → Ωb → ℝ)
    (P : Measure BrownianPath) (α β : ℝ) (φ : BoundedContinuousFunction ℝ ℝ)
    (hV : ∀ m (hm : m ∈ ReaderPC.𝒰),
      ReaderPC.controlSup PC F B (β • φ) m = controlValue P (β • φ) (toTrial m hm)) :
    ReaderPC.freeEnergy PC F B α (β • φ) = variationalValue P α β φ :=
  sInf_image_𝒰_eq_iInf_trial (fun m => controlValue P (β • φ) m)
    (fun m => ReaderPC.controlSup PC F B (β • φ) m) hV α

end ClosureP

end

#print axioms ClosureP.toTrial
#print axioms ClosureP.ofTrial
#print axioms ClosureP.ofTrial_mem
#print axioms ClosureP.toTrial_ofTrial
#print axioms ClosureP.ofTrial_toTrial_eqOn
#print axioms ClosureP.tailIntegral_toTrial
#print axioms ClosureP.entropy_toTrial
#print axioms ClosureP.entropy_ofTrial
#print axioms ClosureP.entropy_congr_Icc
#print axioms ClosureP.sInf_image_𝒰_eq_iInf_trial
#print axioms ClosureP.freeEnergy_eq_variationalValue
