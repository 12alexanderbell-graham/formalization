import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedC
import Closure.DGiry
import Closure.DJunk
import Closure.DMeas
import Closure.DHierC
import Closure.DModelB
import Closure.DModelC
import Closure.DFunB

/-!
# Closure.DFunC: reader C's functional and `Phi_r` versus the frozen `functional` and `phi`

Referee lemmas L6, L8, L9 for reader C (`ReaderDC`), on top of DHierC (`hierC`,
`integral_log_buildT_hierC`), DMeas (measurability, no junk in `logMean`), DJunk (bounds, `phiSet`)
and DModelB (`thetaLaw`). Helper lemmas reused from DFunB: `liftTheta`, `edge_pos`,
`integrable_norm_thetaLaw`, `exponents_iff_adm` (reader B's `Adm` has the same body as reader C's).

* **G1** `log_VsC_eq_siteLog`, `VsC_mem_Icc`, `CthetaC_mem_Icc`: reader C's integrands `Vs`, `Ctheta`
  are `exp ∘ siteLog`, `edge`, and lie in `[e^{-c}, e^c]`.
* **G2 (L9)** `site_k_eqC` (η-integral by `integral_log_buildT_hierC`; the swap `∫ h ∫ θs` ↔
  `∫ θs ∫ h` by `integral_prod_symm` / `integral_prod` with integrability; θ-marginal),
  `site_term_eqC` (Poisson weights `poissonPMFReal (toNNReal (α p))`), `edge_term_eqC`, and
  `Bfun_hierC_eq_functional`.
* **G3 (L8)** `exponents_iff_admC`, `Bfun_congr_admC`, `PhiC_eq_phi` (reader C's nested `⨅` over a
  nonempty family bounded below by `-functionalBound M`, by `ciInf` lemmas), `variationalValue_eq_iInf_PhiC`,
  `PhiC_congr` (transport along equal measures and density).
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

/-! ## G1: reader C's integrands -/

section Integrands
variable {p : ℕ}

theorem mem_Icc_of_abs_log_le {v c : ℝ} (hv : 0 < v) (h : |Real.log v| ≤ c) :
    v ∈ Set.Icc (Real.exp (-c)) (Real.exp c) := by
  have hb := abs_le.1 h
  constructor
  · calc Real.exp (-c) ≤ Real.exp (Real.log v) := Real.exp_le_exp.2 hb.1
      _ = v := Real.exp_log hv
  · calc v = Real.exp (Real.log v) := (Real.exp_log hv).symm
      _ ≤ Real.exp c := Real.exp_le_exp.2 hb.2

theorem VsC_pos {k : ℕ} (θs : Fin k → ReaderDC.Theta p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    0 < ReaderDC.Vs θs h x := by
  unfold ReaderDC.Vs
  exact mul_pos (by norm_num) (Finset.sum_pos (fun ε _ => Real.exp_pos _) Finset.univ_nonempty)

theorem log_VsC_eq_siteLog {k : ℕ} (theta : Fin k → InteractionSample p) (h : ℝ)
    (x : Fin k × Fin (p - 1) → ℝ) :
    Real.log (ReaderDC.Vs (fun j => (theta j).1) h x) = siteLog theta h x := by
  unfold ReaderDC.Vs siteLog
  rw [one_div_mul_eq_div]
  rfl

theorem abs_log_VsC_le {k : ℕ} (θs : Fin k → ReaderDC.Theta p) (h : ℝ) :
    ∀ x, |Real.log (ReaderDC.Vs θs h x)| ≤ |h| + ∑ j, ‖θs j‖ := by
  intro x
  have e : Real.log (ReaderDC.Vs θs h x) = siteLog (liftTheta θs) h x :=
    log_VsC_eq_siteLog (liftTheta θs) h x
  rw [e]
  exact abs_siteLog_le (liftTheta θs) h x

theorem VsC_mem_Icc {k : ℕ} (θs : Fin k → ReaderDC.Theta p) (h : ℝ) :
    ∀ x, ReaderDC.Vs θs h x ∈
      Set.Icc (Real.exp (-(|h| + ∑ j, ‖θs j‖))) (Real.exp (|h| + ∑ j, ‖θs j‖)) :=
  fun x => mem_Icc_of_abs_log_le (VsC_pos θs h x) (abs_log_VsC_le θs h x)

theorem measurable_VsC {k : ℕ} (θs : Fin k → ReaderDC.Theta p) (h : ℝ) :
    Measurable (fun x => ReaderDC.Vs θs h x) := by
  unfold ReaderDC.Vs ReaderDC.Utheta ReaderDC.qf
  fun_prop

theorem measurable_log_VsC_joint {k : ℕ} :
    Measurable (fun w : ((Fin k → ReaderDC.Theta p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
      Real.log (ReaderDC.Vs w.1.1 w.1.2 w.2)) := by
  unfold ReaderDC.Vs ReaderDC.Utheta ReaderDC.qf
  fun_prop

theorem CthetaC_eq_edge (θ : ReaderDC.Theta p) (x : Fin p → ℝ) :
    ReaderDC.Ctheta θ x = edge θ x := rfl

theorem measurable_CthetaC (θ : ReaderDC.Theta p) : Measurable (fun x => ReaderDC.Ctheta θ x) := by
  unfold ReaderDC.Ctheta ReaderDC.qf
  fun_prop

theorem CthetaC_mem_Icc (θ : ReaderDC.Theta p) :
    ∀ x, ReaderDC.Ctheta θ x ∈ Set.Icc (Real.exp (-‖θ‖)) (Real.exp ‖θ‖) :=
  fun x => mem_Icc_of_abs_log_le (edge_pos θ x) (abs_log_edge_le θ x)

end Integrands

/-! ## G2 (L9): `ReaderDC.Bfun = functional` -/

section G2
variable {p : ℕ}

/-- The η-integral of reader C's site integrand is the frozen `trialLog`. -/
theorem site_eta_eqC (r : ℕ) (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (mC : ℕ → ℝ) (hmC : ∀ i : Fin r, mC (i + 1) = m i) {k : ℕ}
    (θs : Fin k → ReaderDC.Theta p) (h : ℝ) :
    ∫ η : Fin k × Fin (p - 1) → ReaderDC.Hier r,
        Real.log (ReaderDC.buildT r mC (ReaderDC.Vs θs h) η)
          ∂(Measure.pi fun _ : Fin k × Fin (p - 1) =>
            (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure (ReaderDC.Hier r))) =
      trialLog r ζ m (fun x => Real.log (ReaderDC.Vs θs h x)) :=
  integral_log_buildT_hierC (measurable_VsC θs h) (VsC_mem_Icc θs h) r m mC hmC hm ζ

/-- The η-integral of reader C's edge integrand is the frozen `trialLog`. -/
theorem edge_eta_eqC (r : ℕ) (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (mC : ℕ → ℝ) (hmC : ∀ i : Fin r, mC (i + 1) = m i) (θ : ReaderDC.Theta p) :
    ∫ η : Fin p → ReaderDC.Hier r,
        Real.log (ReaderDC.buildT r mC (ReaderDC.Ctheta θ) η)
          ∂(Measure.pi fun _ : Fin p =>
            (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure (ReaderDC.Hier r))) =
      trialLog r ζ m (fun x => Real.log (edge θ x)) :=
  integral_log_buildT_hierC (measurable_CthetaC θ) (CthetaC_mem_Icc θ) r m mC hmC hm ζ

/-- The site term for a fixed number `k` of neighbours (reader C integrates `h` outermost). -/
theorem site_k_eqC (M : Model p) (hM : Admissible M) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mC : ℕ → ℝ) (hmC : ∀ i : Fin r, mC (i + 1) = m i)
    (k : ℕ) :
    ∫ h : ℝ, (∫ θs : Fin k → ReaderDC.Theta p, (∫ η : Fin k × Fin (p - 1) → ReaderDC.Hier r,
          Real.log (ReaderDC.buildT r mC (ReaderDC.Vs θs h) η)
            ∂(Measure.pi fun _ : Fin k × Fin (p - 1) =>
              (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure (ReaderDC.Hier r))))
          ∂(Measure.pi fun _ : Fin k => thetaLaw M)) ∂M.field.toMeasure =
      ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
        ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure) := by
  simp only [site_eta_eqC r ζ m hm mC hmC]
  have hSm : Measurable (fun ω : (Fin k → ReaderDC.Theta p) × ℝ =>
      trialLog r ζ m (fun x => Real.log (ReaderDC.Vs ω.1 ω.2 x))) :=
    measurable_trialLog_param r ζ m
      (G := fun w : ((Fin k → ReaderDC.Theta p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
        Real.log (ReaderDC.Vs w.1.1 w.1.2 w.2)) measurable_log_VsC_joint
  have hθ := integrable_norm_thetaLaw M hM
  have hSi : Integrable (fun ω : (Fin k → ReaderDC.Theta p) × ℝ =>
      trialLog r ζ m (fun x => Real.log (ReaderDC.Vs ω.1 ω.2 x)))
      ((Measure.pi fun _ : Fin k => thetaLaw M).prod M.field.toMeasure) := by
    refine Integrable.mono' ((hM.field_integrable.comp_snd _).add
      ((integrable_sum_eval (thetaLaw M) hθ).comp_fst _)) hSm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact trialLog_abs_le r ζ m _ _ (abs_log_VsC_le ω.1 ω.2)
  have hswap : (∫ h : ℝ, (∫ θs : Fin k → ReaderDC.Theta p,
        trialLog r ζ m (fun x => Real.log (ReaderDC.Vs θs h x))
          ∂(Measure.pi fun _ : Fin k => thetaLaw M)) ∂M.field.toMeasure) =
      ∫ θs : Fin k → ReaderDC.Theta p, (∫ h : ℝ,
        trialLog r ζ m (fun x => Real.log (ReaderDC.Vs θs h x)) ∂M.field.toMeasure)
          ∂(Measure.pi fun _ : Fin k => thetaLaw M) := by
    rw [← integral_prod_symm _ hSi, integral_prod _ hSi]
  rw [hswap]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin k => M.disorder.toMeasure)
    (f := fun _ => (Prod.fst : InteractionSample p → ReaderDC.Theta p))
    (fun _ => measurable_fst.aemeasurable)
  have hφ : Measurable (fun x : Fin k → InteractionSample p => fun i => (x i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hInner : StronglyMeasurable (fun θs : Fin k → ReaderDC.Theta p =>
      ∫ h, trialLog r ζ m (fun x => Real.log (ReaderDC.Vs θs h x)) ∂M.field.toMeasure) :=
    hSm.stronglyMeasurable.integral_prod_right' (ν := M.field.toMeasure)
  unfold thetaLaw
  rw [← hpi, integral_map hφ.aemeasurable hInner.aestronglyMeasurable]
  simp only [log_VsC_eq_siteLog]

theorem toNNReal_alpha_mul (M : Model p) :
    Real.toNNReal ((M.alpha : ℝ) * (p : ℝ)) = M.alpha * (p : ℝ≥0) := by
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  ring

/-- The site term (Poisson mixture over `k`). -/
theorem site_term_eqC (M : Model p) (hM : Admissible M) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mC : ℕ → ℝ) (hmC : ∀ i : Fin r, mC (i + 1) = m i) :
    (∑' k : ℕ, poissonPMFReal (Real.toNNReal ((M.alpha : ℝ) * p)) k *
      (∫ h : ℝ, (∫ θs : Fin k → ReaderDC.Theta p, (∫ η : Fin k × Fin (p - 1) → ReaderDC.Hier r,
          Real.log (ReaderDC.buildT r mC (ReaderDC.Vs θs h) η)
            ∂(Measure.pi fun _ : Fin k × Fin (p - 1) =>
              (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure (ReaderDC.Hier r))))
          ∂(Measure.pi fun _ : Fin k => thetaLaw M)) ∂M.field.toMeasure)) =
      ∫ k : ℕ, ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
        ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)
      ∂poissonMeasure (M.alpha * p) := by
  rw [integral_poissonMeasure]
  refine tsum_congr fun k => ?_
  rw [smul_eq_mul, site_k_eqC M hM r ζ m hm mC hmC k, toNNReal_alpha_mul]
  rfl

/-- The edge term. -/
theorem edge_term_eqC (M : Model p) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mC : ℕ → ℝ) (hmC : ∀ i : Fin r, mC (i + 1) = m i) :
    ∫ θ : ReaderDC.Theta p, (∫ η : Fin p → ReaderDC.Hier r,
          Real.log (ReaderDC.buildT r mC (ReaderDC.Ctheta θ) η)
            ∂(Measure.pi fun _ : Fin p =>
              (ReaderDC.hierPM (hierC (r + 1) ζ) : Measure (ReaderDC.Hier r))))
          ∂(thetaLaw M) =
      ∫ theta : InteractionSample p,
        trialLog r ζ m (fun x => Real.log (edge theta.1 x)) ∂M.disorder.toMeasure := by
  simp only [edge_eta_eqC r ζ m hm mC hmC]
  have hm2 : Measurable (fun θ : ReaderDC.Theta p =>
      trialLog r ζ m (fun x => Real.log (edge θ x))) :=
    measurable_trialLog_param r ζ m
      (G := fun w : ReaderDC.Theta p × (Fin p → ℝ) => Real.log (edge w.1 w.2))
      (by unfold edge q; fun_prop)
  unfold thetaLaw
  rw [integral_map measurable_fst.aemeasurable hm2.aestronglyMeasurable]

/-- **G2 (L9).** Reader C's functional on the transported `ζ`, with exponents `mC (i+1) = m i`,
is the frozen `functional`. -/
theorem Bfun_hierC_eq_functional (M : Model p) (hM : Admissible M) (r : ℕ)
    (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mC : ℕ → ℝ)
    (hmC : ∀ i : Fin r, mC (i + 1) = m i) :
    ReaderDC.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r (hierC (r + 1) ζ) mC =
      functional M r ζ m := by
  unfold ReaderDC.Bfun functional
  have hp : 1 ≤ p := by have := hM.arity; omega
  rw [site_term_eqC M hM r ζ m hm mC hmC, edge_term_eqC M r ζ m hm mC hmC,
    Nat.cast_sub hp, Nat.cast_one]

end G2

/-! ## G3 (L8): exponents, `Phi = phi`, `variationalValue = ⨅ Phi` -/

section G3
variable {p : ℕ}

theorem exponents_iff_admC {r : ℕ} (m : Fin r → ℝ) (mC : ℕ → ℝ)
    (hmC : ∀ i : Fin r, mC (i + 1) = m i) : Exponents m ↔ ReaderDC.Adm r mC :=
  exponents_iff_adm m mC hmC

theorem admC_pos {r : ℕ} {mC : ℕ → ℝ} (hA : ReaderDC.Adm r mC) (i : Fin r) : 0 < mC (i + 1) :=
  (hA.1 (i + 1) (by omega) (by have := i.isLt; omega)).1

/-- `Bfun` depends on `mC` only through `mC 1, …, mC r` (for admissible `mC`). -/
theorem Bfun_congr_admC (M : Model p) (hM : Admissible M) (r : ℕ) (ζ' : ReaderDC.Hier (r + 1))
    (mC mC' : ℕ → ℝ) (hA : ReaderDC.Adm r mC) (h : ∀ i, 1 ≤ i → i ≤ r → mC i = mC' i) :
    ReaderDC.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' mC =
      ReaderDC.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' mC' := by
  rw [← hierC_apply_symm_apply (r + 1) ζ',
    Bfun_hierC_eq_functional M hM r _ (fun i => mC (i + 1)) (admC_pos hA) mC (fun i => rfl),
    Bfun_hierC_eq_functional M hM r _ (fun i => mC (i + 1)) (admC_pos hA) mC'
      (fun i => (h (i + 1) (by omega) (by have := i.isLt; omega)).symm)]

theorem hierC_nonempty (r : ℕ) : Nonempty (ReaderDC.Hier r) := by
  have := hierarchy_nonempty r
  exact ⟨hierC r (Classical.arbitrary _)⟩

theorem admC_nonempty (r : ℕ) : Nonempty {m : ℕ → ℝ // ReaderDC.Adm r m} :=
  ⟨⟨mCof (fun i : Fin r => ((i : ℝ) + 1) / (r + 1)),
    (exponents_iff_admC _ _ (mCof_succ _)).1 (exponents_exist r)⟩⟩

/-- Every value of reader C's functional (on the model's data, admissible exponents) lies in the
frozen set `phiSet M r`. -/
theorem BfunC_mem_phiSet (M : Model p) (hM : Admissible M) (r : ℕ) (ζ' : ReaderDC.Hier (r + 1))
    (mC : ℕ → ℝ) (hA : ReaderDC.Adm r mC) :
    ReaderDC.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' mC ∈ phiSet M r := by
  refine ⟨(hierC (r + 1)).symm ζ', fun i => mC (i + 1),
    (exponents_iff_admC _ mC (fun i => rfl)).2 hA, ?_⟩
  rw [← Bfun_hierC_eq_functional M hM r _ _ (admC_pos hA) mC (fun i => rfl),
    hierC_apply_symm_apply]

/-- **G3 (L8).** Reader C's `Phi_r` (a nested real `⨅`) on the model's data is the frozen `phi M r`. -/
theorem PhiC_eq_phi (M : Model p) (hM : Admissible M) (r : ℕ) :
    ReaderDC.Phi (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r = phi M r := by
  have := hierC_nonempty (r + 1)
  have := admC_nonempty r
  have hlow : ∀ (ζ' : ReaderDC.Hier (r + 1)) (mC : {m : ℕ → ℝ // ReaderDC.Adm r m}),
      -functionalBound M ≤
        ReaderDC.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' mC.1 :=
    fun ζ' mC => (phiSet_bounds M hM r _ (BfunC_mem_phiSet M hM r ζ' mC.1 mC.2)).1
  have hbdd : ∀ ζ' : ReaderDC.Hier (r + 1), BddBelow (Set.range
      fun mC : {m : ℕ → ℝ // ReaderDC.Adm r m} =>
        ReaderDC.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' mC.1) :=
    fun ζ' => ⟨-functionalBound M, by rintro _ ⟨mC, rfl⟩; exact hlow ζ' mC⟩
  have hbdd2 : BddBelow (Set.range fun ζ' : ReaderDC.Hier (r + 1) =>
      ⨅ mC : {m : ℕ → ℝ // ReaderDC.Adm r m},
        ReaderDC.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' mC.1) :=
    ⟨-functionalBound M, by rintro _ ⟨ζ', rfl⟩; exact le_ciInf (hlow ζ')⟩
  unfold ReaderDC.Phi
  apply le_antisymm
  · rw [phi_eq]
    refine le_csInf (phiSet_nonempty M r) ?_
    rintro v ⟨ζ, m, hE, rfl⟩
    refine (ciInf_le hbdd2 (hierC (r + 1) ζ)).trans ?_
    refine (ciInf_le (hbdd _) ⟨mCof m, (exponents_iff_admC m _ (mCof_succ m)).1 hE⟩).trans_eq ?_
    exact Bfun_hierC_eq_functional M hM r ζ m (fun i => (hE.2 i).1) _ (mCof_succ m)
  · refine le_ciInf fun ζ' => le_ciInf fun mC => ?_
    rw [phi_eq]
    exact csInf_le (phiSet_bddBelow M hM r) (BfunC_mem_phiSet M hM r ζ' mC.1 mC.2)

theorem variationalValue_eq_iInf_PhiC (M : Model p) (hM : Admissible M) :
    variationalValue M =
      ⨅ r : ℕ, ReaderDC.Phi (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r := by
  unfold variationalValue
  congr 1
  funext r
  exact (PhiC_eq_phi M hM r).symm

/-- Reader C's `Phi` transported along equal laws and density. -/
theorem PhiC_congr {α₁ α₂ : ℝ} {μ₁ μ₂ : Measure (ReaderDC.Theta p)} {ν₁ ν₂ : Measure ℝ}
    (h0 : α₁ = α₂) (h1 : μ₁ = μ₂) (h2 : ν₁ = ν₂) (r : ℕ) :
    ReaderDC.Phi α₁ μ₁ ν₁ r = ReaderDC.Phi α₂ μ₂ ν₂ r := by
  subst h0 h1 h2
  rfl

/-- `variationalValue M` as reader C's `⨅ r, Phi_r` on any data equal to the model's. -/
theorem variationalValue_eq_iInf_PhiC_of_eq (M : Model p) (hM : Admissible M) {α : ℝ}
    {μθ : Measure (ReaderDC.Theta p)} {μh : Measure ℝ} (hα : (M.alpha : ℝ) = α)
    (hθ : thetaLaw M = μθ) (hh : M.field.toMeasure = μh) :
    variationalValue M = ⨅ r : ℕ, ReaderDC.Phi α μθ μh r := by
  rw [variationalValue_eq_iInf_PhiC M hM]
  congr 1
  funext r
  exact PhiC_congr hα hθ hh r

end G3

end ClosureD

#print axioms ClosureD.log_VsC_eq_siteLog
#print axioms ClosureD.site_eta_eqC
#print axioms ClosureD.edge_eta_eqC
#print axioms ClosureD.site_k_eqC
#print axioms ClosureD.site_term_eqC
#print axioms ClosureD.edge_term_eqC
#print axioms ClosureD.Bfun_hierC_eq_functional
#print axioms ClosureD.exponents_iff_admC
#print axioms ClosureD.Bfun_congr_admC
#print axioms ClosureD.BfunC_mem_phiSet
#print axioms ClosureD.PhiC_eq_phi
#print axioms ClosureD.variationalValue_eq_iInf_PhiC
#print axioms ClosureD.PhiC_congr
#print axioms ClosureD.variationalValue_eq_iInf_PhiC_of_eq
