import Mathlib
import ComparatorChallenges.BoltzmannNonuniqueness
import Readings.BoltzmannC
import Closure.BTorus
import Closure.BPieces
import Closure.BColl

/-!
# W6b `BClauseB` (run 2026-12-09T1828Z, wave 2): reader C's clauses (iii)

From a frozen solution `AdmissibleGlobal f₀ F` with a good representative `Ft` (measurable,
nonnegative, `Ft t =ᵐ F t` for `t ≥ 0`) and a datum representative `g₀ =ᵐ f₀`, reader C's
solution `Fl t p = Ft t (liftP p)` with datum `F0l p = g₀ (liftP p)` satisfies the four
conjuncts (iii) of `ReaderBzC.IsAdmissible`: local mass, total momentum, energy inequality and
entropy inequality.
-/

noncomputable section

namespace ClosureBz.ClauseB

open MeasureTheory Set Filter OAI.BoltzmannNonuniqueness ClosureBz.Torus
open scoped ENNReal

/-! ## Local mass: reader C's mass tests are zero -/

/-- A velocity-independent reader C test that vanishes for large `|v|` vanishes everywhere
(copied from `BRef1.readerC_mass_test_zero`). -/
theorem mass_test_zero (φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ)
    (hφ : ReaderBzC.IsTest φ) (hv : ∀ t x v w, φ t x v = φ t x w) : ∀ t x v, φ t x v = 0 := by
  obtain ⟨-, -, R, hR⟩ := hφ
  intro t x v
  obtain ⟨w, hw⟩ : ∃ w : ReaderBzC.Vel, R < ‖w‖ := by
    obtain ⟨u, hu⟩ := exists_norm_eq ReaderBzC.Vel (by positivity : (0 : ℝ) ≤ |R| + 1)
    exact ⟨u, by rw [hu]; linarith [le_abs_self R]⟩
  rw [hv t x v w]
  exact hR t x w (Or.inr hw)

theorem local_mass {Ft : Evolution} {g₀ : Density} :
    ∀ φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ, ReaderBzC.IsTest φ → (∀ t x v w, φ t x v = φ t x w) →
      (∫ s, (fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) s.1 s.2 *
          ReaderBzC.Dt φ s.1 s.2.1 s.2.2
          ∂((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) +
        (∫ p, (fun p => g₀ (ClosureBz.Torus.liftP p)) p * φ 0 p.1 p.2 ∂(ReaderBzC.μΩ)) = 0 := by
  intro φ hφ hv
  have h0 := mass_test_zero φ hφ hv
  have hφ0 : φ = fun _ _ _ => 0 := funext fun t => funext fun x => funext fun v => h0 t x v
  subst hφ0
  simp [ReaderBzC.Dt]

/-! ## Transport of the moments -/

theorem relativeEntropy_congr {f g : Density} (h : f =ᵐ[volume] g) :
    relativeEntropy f = relativeEntropy g := by
  unfold relativeEntropy
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

theorem Hent_liftP (h : Density) :
    ReaderBzC.Hent (fun p => h (liftP p)) = relativeEntropy h := by
  unfold ReaderBzC.Hent relativeEntropy
  simp_rw [ClosureBz.Pieces.Mx_eq]
  exact integral_liftP (fun z : Phase => h z * Real.log (h z / maxwellian z.2) - h z + maxwellian z.2)

theorem momentum_liftP (h : Density) :
    (∫ p, h (liftP p) • p.2 ∂(ReaderBzC.μΩ)) = momentum h := by
  unfold momentum
  exact integral_liftP (fun z : Phase => h z • z.2)

theorem energy_liftP (h : Density) :
    (∫⁻ p, ENNReal.ofReal (h (liftP p)) * ENNReal.ofReal (‖p.2‖ ^ 2) ∂(ReaderBzC.μΩ)) =
      ∫⁻ z, ENNReal.ofReal (h z) * ENNReal.ofReal (‖z.2‖ ^ 2) :=
  lintegral_liftP (fun z : Phase => ENNReal.ofReal (h z) * ENNReal.ofReal (‖z.2‖ ^ 2))

theorem ofReal_energy_congr {f g : Density} (hf : FiniteEntropyDatum f) (h : g =ᵐ[volume] f) :
    (∫⁻ z, ENNReal.ofReal (g z) * ENNReal.ofReal (‖z.2‖ ^ 2)) = ENNReal.ofReal (energy f) := by
  rw [ClosureBz.Pieces.ofReal_energy hf]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

/-! ## Entropy dissipation along the lift -/

/-- The frozen dissipation integrand on `Phase × (ℝ³ × S²)`. -/
def dissipIntegrand (h : Density) (c : Phase × (Velocity × Sphere)) : ℝ≥0∞ :=
  ENNReal.ofReal (collisionKernel c.1.2 c.2.1 c.2.2) *
    extendedEntropyProduction
      (h (c.1.1, scatterLeft c.1.2 c.2.1 c.2.2) * h (c.1.1, scatterRight c.1.2 c.2.1 c.2.2))
      (h c.1 * h (c.1.1, c.2.1))

theorem Dissip_liftP (h : Density) (hh : ∀ z, 0 ≤ h z) :
    ReaderBzC.Dissip (fun p => h (liftP p)) = entropyDissipation h := by
  unfold ReaderBzC.Dissip entropyDissipation
  congr 1
  have hS : ReaderBzC.μS = sphereArea := rfl
  rw [hS]
  -- step 1: reader C's integrand is the frozen one along `liftP × id`
  have e1 : ∀ q : (ReaderBzC.Xs × ReaderBzC.Vel) × (ReaderBzC.Vel × ReaderBzC.Sph),
      ENNReal.ofReal |ReaderBzC.aC q.1.2 q.2.1 (q.2.2 : ReaderBzC.Vel)| *
        ReaderBzC.dlog
          (h (liftP (q.1.1, ReaderBzC.vPrime q.1.2 q.2.1 (q.2.2 : ReaderBzC.Vel))) *
            h (liftP (q.1.1, ReaderBzC.vStar q.1.2 q.2.1 (q.2.2 : ReaderBzC.Vel))))
          (h (liftP q.1) * h (liftP (q.1.1, q.2.1))) =
      dissipIntegrand h (Prod.map liftP id q) := by
    intro q
    rw [ClosureBz.Pieces.dlog_eq (mul_nonneg (hh _) (hh _)) (mul_nonneg (hh _) (hh _))]
    rfl
  simp_rw [e1]
  -- step 2: `liftP × id` is measure preserving (via the embedding `lowerP × id`)
  have hmp : MeasurePreserving (Prod.map lowerP (id : Velocity × Sphere → Velocity × Sphere))
      ((volume : Measure Phase).prod ((volume : Measure Velocity).prod sphereArea))
      (ReaderBzC.μΩ.prod ((volume : Measure Velocity).prod sphereArea)) :=
    measurePreserving_lowerP.prod (MeasurePreserving.id _)
  have hemb : MeasurableEmbedding
      (Prod.map lowerP (id : Velocity × Sphere → Velocity × Sphere)) :=
    measurableEmbedding_lowerP.prodMap MeasurableEmbedding.id
  rw [← hmp.lintegral_comp_emb hemb]
  have e2 : ∀ c : Phase × (Velocity × Sphere),
      dissipIntegrand h (Prod.map liftP id (Prod.map lowerP id c)) = dissipIntegrand h c := by
    intro c
    show dissipIntegrand h (liftP (lowerP c.1), c.2) = _
    rw [liftP_lowerP]
  simp_rw [e2]
  -- step 3: reassociate
  rw [← assoc_measurePreserving.lintegral_comp_emb
    (MeasurableEquiv.prodAssoc (α := Position) (β := Velocity)
      (γ := Velocity × Sphere)).measurableEmbedding]
  rfl

/-! ## The four clauses (iii) -/

section Clauses

variable {f₀ : Density} {F : Evolution} {Ft : Evolution} {g₀ : Density}

theorem momentum_clause (hA : AdmissibleGlobal f₀ F)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t, 0 ≤ t →
      (∫ p, (fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) t p •
          p.2 ∂(ReaderBzC.μΩ)) =
        ∫ p, (fun p => g₀ (ClosureBz.Torus.liftP p)) p • p.2 ∂(ReaderBzC.μΩ) := by
  intro t ht
  beta_reduce
  rw [momentum_liftP, momentum_liftP]
  have e1 : momentum (Ft t) = momentum (F t) := by
    unfold momentum
    refine integral_congr_ae ?_
    filter_upwards [hFe t ht] with z hz
    rw [hz]
  have e2 : momentum g₀ = momentum f₀ := by
    unfold momentum
    refine integral_congr_ae ?_
    filter_upwards [hgf] with z hz
    rw [hz]
  rw [e1, e2]
  exact hA.momentum_conservation t ht

theorem energy_clause (hA : AdmissibleGlobal f₀ F)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal
          ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) t p) *
          ENNReal.ofReal (‖p.2‖ ^ 2) ∂(ReaderBzC.μΩ)) ≤
        ∫⁻ p, ENNReal.ofReal ((fun p => g₀ (ClosureBz.Torus.liftP p)) p) *
          ENNReal.ofReal (‖p.2‖ ^ 2) ∂(ReaderBzC.μΩ) := by
  intro t ht
  beta_reduce
  rw [energy_liftP, energy_liftP, ofReal_energy_congr (hA.finite_each_time t ht) (hFe t ht),
    ofReal_energy_congr hA.datum hgf]
  exact ENNReal.ofReal_le_ofReal (hA.energy_inequality t ht)

theorem entropy_clause (hA : AdmissibleGlobal f₀ F) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    ∀ t, 0 ≤ t →
      ENNReal.ofReal (ReaderBzC.Hent
          ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) t)) +
        (∫⁻ s in Icc 0 t, ReaderBzC.Dissip
          ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) s)) ≤
        ENNReal.ofReal (ReaderBzC.Hent (fun p => g₀ (ClosureBz.Torus.liftP p))) := by
  intro t ht
  beta_reduce
  rw [Hent_liftP, Hent_liftP, relativeEntropy_congr (hFe t ht), relativeEntropy_congr hgf]
  have e : (∫⁻ s in Icc 0 t, ReaderBzC.Dissip (fun p => Ft s (liftP p))) =
      ∫⁻ s in Icc 0 t, entropyDissipation (F s) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [Dissip_liftP (Ft s) (hF0 s), ClosureBz.entropyDissipation_congr_ae (hFe s hs.1)]
  rw [e]
  exact hA.entropy_inequality t ht

/-- The four conjuncts (iii) of reader C's `IsAdmissible`, with `F := Fl`, `F0 := F0l`,
in the order and form of `ReaderBzC.IsAdmissible`. -/
theorem clauseB (hA : AdmissibleGlobal f₀ F) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀) :
    (∀ φ : ℝ → ReaderBzC.Xs → ReaderBzC.Vel → ℝ, ReaderBzC.IsTest φ → (∀ t x v w, φ t x v = φ t x w) →
      (∫ s, (fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) s.1 s.2 *
          ReaderBzC.Dt φ s.1 s.2.1 s.2.2
          ∂((volume.restrict (Ici (0 : ℝ))).prod ReaderBzC.μΩ)) +
        (∫ p, (fun p => g₀ (ClosureBz.Torus.liftP p)) p * φ 0 p.1 p.2 ∂(ReaderBzC.μΩ)) = 0) ∧
    (∀ t, 0 ≤ t →
      (∫ p, (fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) t p •
          p.2 ∂(ReaderBzC.μΩ)) =
        ∫ p, (fun p => g₀ (ClosureBz.Torus.liftP p)) p • p.2 ∂(ReaderBzC.μΩ)) ∧
    (∀ t, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal
          ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) t p) *
          ENNReal.ofReal (‖p.2‖ ^ 2) ∂(ReaderBzC.μΩ)) ≤
        ∫⁻ p, ENNReal.ofReal ((fun p => g₀ (ClosureBz.Torus.liftP p)) p) *
          ENNReal.ofReal (‖p.2‖ ^ 2) ∂(ReaderBzC.μΩ)) ∧
    (∀ t, 0 ≤ t →
      ENNReal.ofReal (ReaderBzC.Hent
          ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) t)) +
        (∫⁻ s in Icc 0 t, ReaderBzC.Dissip
          ((fun (t : ℝ) (p : ReaderBzC.Xs × ReaderBzC.Vel) => Ft t (ClosureBz.Torus.liftP p)) s)) ≤
        ENNReal.ofReal (ReaderBzC.Hent (fun p => g₀ (ClosureBz.Torus.liftP p)))) :=
  ⟨local_mass, momentum_clause hA hFe hgf, energy_clause hA hFe hgf,
    entropy_clause hA hF0 hFe hgf⟩

/-- Fit check: `clauseB`'s statement is exactly the tail (iii) of `ReaderBzC.IsAdmissible`
at `F := Fl`, `F0 := F0l` (so wave 3 can close `IsAdmissible` with `⟨..., clauseB ...⟩`). -/
example (hA : AdmissibleGlobal f₀ F) (hF0 : ∀ t z, 0 ≤ Ft t z)
    (hFe : ∀ t, 0 ≤ t → Ft t =ᵐ[volume] F t) (hgf : g₀ =ᵐ[volume] f₀)
    (P : ReaderBzC.IsAdmissible (fun p => g₀ (ClosureBz.Torus.liftP p))
      (fun t p => Ft t (ClosureBz.Torus.liftP p))) :
    ReaderBzC.IsAdmissible (fun p => g₀ (ClosureBz.Torus.liftP p))
      (fun t p => Ft t (ClosureBz.Torus.liftP p)) :=
  ⟨P.1, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2.1, P.2.2.2.2.2.2.1, P.2.2.2.2.2.2.2.1,
    clauseB hA hF0 hFe hgf⟩

end Clauses

end ClosureBz.ClauseB

#print axioms ClosureBz.ClauseB.mass_test_zero
#print axioms ClosureBz.ClauseB.local_mass
#print axioms ClosureBz.ClauseB.Hent_liftP
#print axioms ClosureBz.ClauseB.Dissip_liftP
#print axioms ClosureBz.ClauseB.momentum_clause
#print axioms ClosureBz.ClauseB.energy_clause
#print axioms ClosureBz.ClauseB.entropy_clause
#print axioms ClosureBz.ClauseB.clauseB
