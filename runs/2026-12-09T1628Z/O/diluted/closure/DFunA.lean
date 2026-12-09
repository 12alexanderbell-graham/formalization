import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedA
import Closure.DGiry
import Closure.DJunk
import Closure.DMeas
import Closure.DModelB
import Closure.DHierA

/-!
# Closure.DFunA: reader A's functional and `Phi_r` versus the frozen `functional` and `phi`

On top of DHierA (`hierA`, the power form `log_toReal_nestT`), DMeas (no junk in `logMean`),
DJunk (bounds, `phi_isGLB`, `variationalValue_isGLB`, Poisson mean) and DModelB (`thetaLaw`).

* **A1** `infinitePi_map_comp_injective`: the image of an iid `infinitePi` under restriction along an
  injection from a finite index type is the finite product (`Measure.pi_eq` + `infinitePi_pi`).
* **A2** `log_T0Vs_eq`: `log (T0Vs r m ω).toReal` is the frozen `logMean` of `siteLog` at the
  labels `(hierA r).symm ∘ ω.2.2.2 ∘ (val × id)` (`siteIntegrandA`); `log_T0Ve_eq` likewise.
* **A3** `integrable_siteIntegrandA`, `site_term_eqA`: integrating `k` first (`integral_prod` over
  the Poisson factor), each `k`-section is a push-forward to `(⊗_{Fin k} μθ) ⊗ μh ⊗ (⊗ ζ)` and then
  the frozen iterated integral; θ-marginal by `Measure.pi_map_pi`. `edge_term_eqA` the same.
* **A4** `Bfun_hierA_eq_functional`, `Phi_eq_phiA` (EReal infimum = coercion of the real infimum),
  `variationalValue_eq_iInf_PhiA`.
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

/-! ## A1: finite marginals of `infinitePi` -/

section Marginal

theorem infinitePi_map_comp_injective {ι ι' : Type*} [Fintype ι'] {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (e : ι' → ι)
    (he : Function.Injective e) :
    (Measure.infinitePi fun _ : ι => μ).map (fun x i' => x (e i')) =
      Measure.pi fun _ : ι' => μ := by
  classical
  have hmeas : Measurable (fun (x : ι → X) (i' : ι') => x (e i')) :=
    measurable_pi_iff.2 fun i' => measurable_pi_apply (e i')
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  set t' : ι → Set X := fun i => ⋂ i' : ι', ⋂ (_ : e i' = i), t i' with ht'
  have hpre : (fun (x : ι → X) (i' : ι') => x (e i')) ⁻¹' Set.univ.pi t =
      Set.pi ((Finset.univ.image e : Finset ι) : Set ι) t' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range, ht', Set.mem_iInter]
    constructor
    · rintro h _ ⟨a, rfl⟩ i' hi'
      rw [← he hi']
      exact h i'
    · intro h i'
      exact h (e i') ⟨i', rfl⟩ i' rfl
  have hmt : ∀ i ∈ Finset.univ.image e, MeasurableSet (t' i) := fun i _ =>
    MeasurableSet.iInter fun i' => MeasurableSet.iInter fun _ => ht i'
  rw [hpre, Measure.infinitePi_pi _ hmt, Finset.prod_image he.injOn]
  refine Finset.prod_congr rfl fun i' _ => ?_
  congr 1
  ext y
  simp only [ht', Set.mem_iInter]
  exact ⟨fun h => h i' rfl, fun hy j hj => by rw [he hj]; exact hy⟩

theorem integrable_eval_infinitePiA {ι : Type*} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ) (i : ι) :
    Integrable (fun x : ι → X => f (x i)) (Measure.infinitePi fun _ : ι => μ) :=
  ((measurePreserving_eval_infinitePi (fun _ : ι => μ) i).integrable_comp
    hf.aestronglyMeasurable).2 hf

theorem integral_eval_infinitePiA {ι : Type*} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ) (i : ι) :
    ∫ x : ι → X, f (x i) ∂(Measure.infinitePi fun _ : ι => μ) = ∫ y, f y ∂μ := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ι => μ) i
  have h1 : AEStronglyMeasurable f ((Measure.infinitePi fun _ : ι => μ).map (Function.eval i)) := by
    rw [hmp.map_eq]; exact hf.aestronglyMeasurable
  calc ∫ x : ι → X, f (x i) ∂(Measure.infinitePi fun _ : ι => μ)
      = ∫ y, f y ∂((Measure.infinitePi fun _ : ι => μ).map (Function.eval i)) :=
        (integral_map hmp.measurable.aemeasurable h1).symm
    _ = ∫ y, f y ∂μ := by rw [hmp.map_eq]

end Marginal

/-! ## A2: the two integrands -/

section Integrands
variable {p : ℕ}

/-- A frozen interaction sample with given `θ` (the other coordinates are irrelevant here). -/
def liftThetaA {k : ℕ} (θs : Fin k → ReaderDA.Θ p) : Fin k → InteractionSample p :=
  fun j => (θs j, 0, 0, fun _ _ => 0)

theorem measurable_liftThetaA {k : ℕ} : Measurable (liftThetaA (p := p) (k := k)) := by
  unfold liftThetaA
  fun_prop

theorem log_VsA_eq_siteLog {k : ℕ} (θs : ℕ → ReaderDA.Θ p) (h : ℝ)
    (x : Fin k × Fin (p - 1) → ℝ) :
    Real.log (ReaderDA.Vs k θs h x) = siteLog (liftThetaA (fun j : Fin k => θs j)) h x := by
  unfold ReaderDA.Vs siteLog
  rw [one_div_mul_eq_div]
  rfl

theorem VsA_pos {k : ℕ} (θs : ℕ → ReaderDA.Θ p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    0 < ReaderDA.Vs k θs h x := by
  unfold ReaderDA.Vs
  exact mul_pos (by norm_num) (Finset.sum_pos (fun ε _ => Real.exp_pos _) Finset.univ_nonempty)

theorem abs_log_VsA_le {k : ℕ} (θs : ℕ → ReaderDA.Θ p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    |Real.log (ReaderDA.Vs k θs h x)| ≤ |h| + ∑ j : Fin k, ‖θs j‖ := by
  rw [log_VsA_eq_siteLog]
  exact abs_siteLog_le _ h x

theorem measurable_VsA {k : ℕ} (θs : ℕ → ReaderDA.Θ p) (h : ℝ) :
    Measurable (fun x : Fin k × Fin (p - 1) → ℝ => ReaderDA.Vs k θs h x) := by
  unfold ReaderDA.Vs ReaderDA.Uθ ReaderDA.q
  fun_prop

theorem VeA_eq_edge (θ : ReaderDA.Θ p) (x : Fin p → ℝ) : ReaderDA.Ve θ x = edge θ x := rfl

theorem edgeA_pos (θ : Interaction p) (x : Fin p → ℝ) : 0 < edge θ x := by
  unfold edge
  exact Finset.sum_pos (fun s _ => mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun l _ => q_pos _ _)) Finset.univ_nonempty

theorem measurable_VeA (θ : ReaderDA.Θ p) : Measurable (fun x : Fin p → ℝ => ReaderDA.Ve θ x) := by
  unfold ReaderDA.Ve ReaderDA.Cθ ReaderDA.q
  fun_prop

/-- The site integrand in frozen form. -/
noncomputable def siteIntegrandA (r : ℕ) (m : Fin r → ℝ)
    (ω : ℕ × (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)) : ℝ :=
  logMean r (siteLog (liftThetaA (fun j : Fin ω.1 => ω.2.1 j)) ω.2.2.1) m
    (fun jl : Fin ω.1 × Fin (p - 1) => (hierA r).symm (ω.2.2.2 (jl.1.val, jl.2)))

/-- **A2 (site).** -/
theorem log_T0Vs_eq (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (ω : ℕ × (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)) :
    Real.log (ReaderDA.T0Vs r m ω).toReal = siteIntegrandA r m ω := by
  unfold ReaderDA.T0Vs siteIntegrandA
  rw [log_toReal_nestT r m hm (measurable_VsA ω.2.1 ω.2.2.1) (VsA_pos ω.2.1 ω.2.2.1)
    (abs_log_VsA_le ω.2.1 ω.2.2.1)]
  exact congrArg (fun g => logMean r g m _) (funext fun x => log_VsA_eq_siteLog _ _ x)

/-- The edge integrand in frozen form. -/
noncomputable def edgeIntegrandA (r : ℕ) (m : Fin r → ℝ)
    (ω : ReaderDA.Θ p × (Fin p → (ReaderDA.Lev r).carrier)) : ℝ :=
  logMean r (fun x => Real.log (edge ω.1 x)) m (fun l => (hierA r).symm (ω.2 l))

/-- **A2 (edge).** -/
theorem log_T0Ve_eq (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (ω : ReaderDA.Θ p × (Fin p → (ReaderDA.Lev r).carrier)) :
    Real.log (ReaderDA.T0Ve r m ω).toReal = edgeIntegrandA r m ω := by
  unfold ReaderDA.T0Ve edgeIntegrandA
  exact log_toReal_nestT r m hm (measurable_VeA ω.1) (fun x => edgeA_pos ω.1 x)
    (fun x => abs_log_edge_le ω.1 x) ω.2

end Integrands

/-! ## A3: the site and edge terms -/

section Terms
variable {p : ℕ}

/-- The non-Poisson part of `siteLaw`. -/
noncomputable def restLawA (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) (r : ℕ)
    (ζ' : (ReaderDA.Lev (r + 1)).carrier) :
    Measure ((ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)) :=
  (Measure.infinitePi fun _ : ℕ => μθ).prod
    (μh.prod (Measure.infinitePi fun _ : ℕ × Fin (p - 1) => ReaderDA.law ζ'))

instance isProbabilityMeasure_restLawA (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (r : ℕ) (ζ' : (ReaderDA.Lev (r + 1)).carrier) :
    IsProbabilityMeasure (restLawA μθ μh r ζ') := by
  unfold restLawA; infer_instance

theorem siteLaw_eq_prod (α : ℝ) (μθ : Measure (ReaderDA.Θ p)) (μh : Measure ℝ) (r : ℕ)
    (ζ' : (ReaderDA.Lev (r + 1)).carrier) :
    ReaderDA.siteLaw p α μθ μh r ζ' =
      (poissonMeasure (α * p).toNNReal).prod (restLawA μθ μh r ζ') := rfl

/-- Restriction of the message labels to `Fin k × Fin (p-1)`, pulled back to the frozen tower. -/
noncomputable def labelMapA (r k : ℕ) :
    (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) → (Fin k × Fin (p - 1) → Hierarchy r) :=
  fun y jl => (hierA r).symm (y (jl.1.val, jl.2))

theorem measurable_labelMapA (r k : ℕ) : Measurable (labelMapA (p := p) r k) :=
  measurable_pi_iff.2 fun jl => (hierA r).symm.measurable.comp (measurable_pi_apply _)

theorem map_labelMapA (r k : ℕ) (ζ : Hierarchy (r + 1)) :
    (Measure.infinitePi fun _ : ℕ × Fin (p - 1) => ReaderDA.law (hierA (r + 1) ζ)).map
        (labelMapA (p := p) r k) =
      Measure.pi fun _ : Fin k × Fin (p - 1) => ζ.toMeasure := by
  have hζ : IsProbabilityMeasure ζ.toMeasure := ζ.2
  have e1 : Measurable (fun (y : ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)
      (jl : Fin k × Fin (p - 1)) => y (jl.1.val, jl.2)) :=
    measurable_pi_iff.2 fun jl => measurable_pi_apply _
  have e2 : Measurable (fun (y : Fin k × Fin (p - 1) → (ReaderDA.Lev r).carrier)
      (jl : Fin k × Fin (p - 1)) => (hierA r).symm (y jl)) :=
    measurable_pi_iff.2 fun jl => (hierA r).symm.measurable.comp (measurable_pi_apply _)
  have hinj : Function.Injective (fun jl : Fin k × Fin (p - 1) => ((jl.1.val, jl.2) : ℕ × Fin (p - 1))) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  have hc : labelMapA (p := p) r k =
      (fun (y : Fin k × Fin (p - 1) → (ReaderDA.Lev r).carrier)
        (jl : Fin k × Fin (p - 1)) => (hierA r).symm (y jl)) ∘
      (fun (y : ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)
        (jl : Fin k × Fin (p - 1)) => y (jl.1.val, jl.2)) := rfl
  rw [hc, ← Measure.map_map e2 e1, infinitePi_map_comp_injective _ _ hinj,
    Measure.pi_map_pi (fun _ => (hierA r).symm.measurable.aemeasurable), law_map_hierA_symm]

/-- The `k`-section map of the site randomness. -/
noncomputable def sectionMapA (r k : ℕ) :
    (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) →
      (Fin k → ReaderDA.Θ p) × ℝ × (Fin k × Fin (p - 1) → Hierarchy r) :=
  Prod.map (fun θs j => θs (j : ℕ)) (Prod.map id (labelMapA r k))

theorem measurable_sectionMapA (r k : ℕ) : Measurable (sectionMapA (p := p) r k) :=
  (measurable_pi_iff.2 fun j => measurable_pi_apply _).prodMap
    (measurable_id.prodMap (measurable_labelMapA r k))

theorem map_sectionMapA (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (r k : ℕ) (ζ : Hierarchy (r + 1)) :
    (restLawA μθ μh r (hierA (r + 1) ζ)).map (sectionMapA r k) =
      (Measure.pi fun _ : Fin k => μθ).prod
        (μh.prod (Measure.pi fun _ : Fin k × Fin (p - 1) => ζ.toMeasure)) := by
  have hζ : IsProbabilityMeasure ζ.toMeasure := ζ.2
  have hθ : Measurable (fun (θs : ℕ → ReaderDA.Θ p) (j : Fin k) => θs (j : ℕ)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  unfold restLawA sectionMapA
  rw [← Measure.map_prod_map _ _ hθ (measurable_id.prodMap (measurable_labelMapA r k)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_labelMapA r k), Measure.map_id,
    infinitePi_map_comp_injective μθ (fun j : Fin k => (j : ℕ)) Fin.val_injective,
    map_labelMapA]

/-- The frozen `k`-section integrand. -/
noncomputable def sectionIntegrandA (r : ℕ) (m : Fin r → ℝ) (k : ℕ)
    (u : (Fin k → ReaderDA.Θ p) × ℝ × (Fin k × Fin (p - 1) → Hierarchy r)) : ℝ :=
  logMean r (siteLog (liftThetaA u.1) u.2.1) m u.2.2

theorem measurable_siteLog_liftA (r k : ℕ) :
    Measurable (fun z : ((Fin k → ReaderDA.Θ p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
      siteLog (liftThetaA z.1.1) z.1.2 z.2) := by
  have hj := measurable_siteLog_joint (p := p) (k := k)
  have hl : Measurable (fun z : ((Fin k → ReaderDA.Θ p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
      ((liftThetaA z.1.1, z.1.2), z.2)) :=
    ((measurable_liftThetaA.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      measurable_snd
  have := hj.comp hl
  exact this

theorem measurable_sectionIntegrandA (r : ℕ) (m : Fin r → ℝ) (k : ℕ) :
    Measurable (sectionIntegrandA (p := p) r m k) := by
  have hG : Measurable (fun z : ((Fin k → ReaderDA.Θ p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
      siteLog (liftThetaA z.1.1) z.1.2 z.2) := measurable_siteLog_liftA r k
  have h := measurable_logMean_param (ι := Fin k × Fin (p - 1))
    (Θ := (Fin k → ReaderDA.Θ p) × ℝ) r m _ hG
  have h2 : Measurable (fun u : (Fin k → ReaderDA.Θ p) × ℝ × (Fin k × Fin (p - 1) → Hierarchy r) =>
      ((u.1, u.2.1), u.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have h3 := h.comp h2
  exact h3

theorem abs_sectionIntegrandA_le (r : ℕ) (m : Fin r → ℝ) (k : ℕ)
    (u : (Fin k → ReaderDA.Θ p) × ℝ × (Fin k × Fin (p - 1) → Hierarchy r)) :
    |sectionIntegrandA r m k u| ≤ |u.2.1| + ∑ j, ‖u.1 j‖ :=
  logMean_abs_le r _ _ (fun x => abs_siteLog_le (liftThetaA u.1) u.2.1 x) m u.2.2

theorem siteIntegrandA_section (r : ℕ) (m : Fin r → ℝ) (k : ℕ)
    (w : (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)) :
    siteIntegrandA r m (k, w) = sectionIntegrandA r m k (sectionMapA r k w) := rfl

theorem measurable_siteIntegrandA (r : ℕ) (m : Fin r → ℝ) :
    Measurable (siteIntegrandA (p := p) r m) :=
  measurable_from_prod_countable_right fun k => by
    have h := (measurable_sectionIntegrandA (p := p) r m k).comp (measurable_sectionMapA r k)
    have e : (fun w => siteIntegrandA (p := p) r m (k, w)) =
        sectionIntegrandA r m k ∘ sectionMapA r k :=
      funext fun w => siteIntegrandA_section r m k w
    rw [e]
    exact h

theorem abs_siteIntegrandA_le (r : ℕ) (m : Fin r → ℝ) (k : ℕ)
    (w : (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)) :
    |siteIntegrandA r m (k, w)| ≤ |w.2.1| + ∑ j : Fin k, ‖w.1 j‖ := by
  rw [siteIntegrandA_section]
  exact abs_sectionIntegrandA_le r m k _

/-- The dominating function on the `k`-section. -/
theorem integrable_siteBoundA (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (r : ℕ) (ζ' : (ReaderDA.Lev (r + 1)).carrier)
    (hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ) (hh : Integrable (fun h : ℝ => |h|) μh)
    (k : ℕ) :
    Integrable (fun w : (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) =>
      |w.2.1| + ∑ j : Fin k, ‖w.1 j‖) (restLawA μθ μh r ζ') := by
  unfold restLawA
  refine Integrable.add ((hh.comp_fst _).comp_snd _) ?_
  refine integrable_finset_sum (Finset.univ : Finset (Fin k)) fun j _ => ?_
  exact (integrable_eval_infinitePiA μθ hθ (j : ℕ)).comp_fst _

theorem integral_siteBoundA (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (r : ℕ) (ζ' : (ReaderDA.Lev (r + 1)).carrier)
    (hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ) (hh : Integrable (fun h : ℝ => |h|) μh)
    (k : ℕ) :
    ∫ w, (|w.2.1| + ∑ j : Fin k, ‖w.1 j‖) ∂(restLawA μθ μh r ζ') =
      (∫ h, |h| ∂μh) + k * ∫ θ, ‖θ‖ ∂μθ := by
  unfold restLawA
  rw [integral_add ((hh.comp_fst _).comp_snd _)
    (integrable_finset_sum (Finset.univ : Finset (Fin k))
      fun j _ => (integrable_eval_infinitePiA μθ hθ (j : ℕ)).comp_fst _),
    integral_finset_sum (Finset.univ : Finset (Fin k))
      fun j _ => (integrable_eval_infinitePiA μθ hθ (j : ℕ)).comp_fst _]
  rw [integral_fun_snd (f := fun v : ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) => |v.1|),
    integral_fun_fst (f := fun h : ℝ => |h|)]
  simp only [probReal_univ, one_smul]
  congr 1
  have hj : ∀ j : Fin k, ∫ a : (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier),
      ‖a.1 (j : ℕ)‖ ∂((Measure.infinitePi fun _ : ℕ => μθ).prod
        (μh.prod (Measure.infinitePi fun _ : ℕ × Fin (p - 1) => ReaderDA.law ζ'))) =
      ∫ θ, ‖θ‖ ∂μθ := fun j => by
    rw [integral_fun_fst (f := fun θs : ℕ → ReaderDA.Θ p => ‖θs (j : ℕ)‖)]
    simp only [probReal_univ, one_smul]
    exact integral_eval_infinitePiA μθ hθ (j : ℕ)
  rw [Finset.sum_congr rfl fun j _ => hj j]
  simp

/-- **A3.** `log T_0 V_s` is integrable for `siteLaw` (on transported `ζ`). -/
theorem integrable_siteIntegrandA (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (α : ℝ) (r : ℕ) (m : Fin r → ℝ)
    (ζ' : (ReaderDA.Lev (r + 1)).carrier)
    (hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ) (hh : Integrable (fun h : ℝ => |h|) μh) :
    Integrable (siteIntegrandA (p := p) r m) (ReaderDA.siteLaw p α μθ μh r ζ') := by
  rw [siteLaw_eq_prod]
  have hmeas := measurable_siteIntegrandA (p := p) r m
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ fun k => ?_, ?_⟩
  · refine Integrable.mono' (integrable_siteBoundA μθ μh r ζ' hθ hh k)
      (hmeas.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact abs_siteIntegrandA_le r m k w
  · refine Integrable.mono' (integrable_poisson_affine _ (∫ h, |h| ∂μh) (∫ θ, ‖θ‖ ∂μθ))
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ← integral_siteBoundA μθ μh r ζ' hθ hh k]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_siteBoundA μθ μh r ζ' hθ hh k) (ae_of_all _ fun w => ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    exact abs_siteIntegrandA_le r m k w

/-- The `k`-section of the site term, for general laws. -/
theorem integral_section_eqA (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (r : ℕ) (m : Fin r → ℝ) (ζ : Hierarchy (r + 1))
    (hθ : Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) μθ) (hh : Integrable (fun h : ℝ => |h|) μh)
    (k : ℕ) :
    ∫ w, siteIntegrandA r m (k, w) ∂(restLawA μθ μh r (hierA (r + 1) ζ)) =
      ∫ θs : Fin k → ReaderDA.Θ p, ∫ h, trialLog r ζ m (siteLog (liftThetaA θs) h) ∂μh
        ∂(Measure.pi fun _ : Fin k => μθ) := by
  have hζ : IsProbabilityMeasure ζ.toMeasure := ζ.2
  have hG := measurable_sectionIntegrandA (p := p) r m k
  simp only [siteIntegrandA_section]
  rw [← integral_map (measurable_sectionMapA r k).aemeasurable
    (by rw [map_sectionMapA]; exact hG.aestronglyMeasurable), map_sectionMapA]
  have hInt : Integrable (sectionIntegrandA (p := p) r m k)
      ((Measure.pi fun _ : Fin k => μθ).prod
        (μh.prod (Measure.pi fun _ : Fin k × Fin (p - 1) => ζ.toMeasure))) := by
    refine Integrable.mono' ((hh.comp_fst _).comp_snd _ |>.add
      ((integrable_sum_eval μθ hθ).comp_fst _)) hG.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs]
    exact abs_sectionIntegrandA_le r m k u
  rw [integral_prod _ hInt]
  refine integral_congr_ae (ae_of_all _ fun θs => ?_)
  have hInt2 : Integrable (fun v => sectionIntegrandA (p := p) r m k (θs, v))
      (μh.prod (Measure.pi fun _ : Fin k × Fin (p - 1) => ζ.toMeasure)) := by
    refine Integrable.mono' ((hh.comp_fst _).add (integrable_const (∑ j, ‖θs j‖)))
      (hG.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs]
    exact abs_sectionIntegrandA_le r m k (θs, v)
  dsimp only
  rw [integral_prod _ hInt2]
  rfl

/-- The `k`-section of the site term, frozen form (θ-marginal of the disorder). -/
theorem integral_section_eq_frozenA (M : Model p) (hM : Admissible M) (r : ℕ) (m : Fin r → ℝ)
    (ζ : Hierarchy (r + 1)) (k : ℕ) :
    ∫ θs : Fin k → ReaderDA.Θ p, ∫ h, trialLog r ζ m (siteLog (liftThetaA θs) h)
        ∂M.field.toMeasure ∂(Measure.pi fun _ : Fin k => thetaLaw M) =
      ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
        ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure) := by
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin k => M.disorder.toMeasure)
    (f := fun _ => (Prod.fst : InteractionSample p → ReaderDA.Θ p))
    (fun _ => measurable_fst.aemeasurable)
  have hφ : Measurable (fun x : Fin k → InteractionSample p => fun i => (x i).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hGm : Measurable (fun z : ((Fin k → ReaderDA.Θ p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
      siteLog (liftThetaA z.1.1) z.1.2 z.2) := measurable_siteLog_liftA r k
  have hSm : Measurable (fun ω : (Fin k → ReaderDA.Θ p) × ℝ =>
      trialLog r ζ m (siteLog (liftThetaA ω.1) ω.2)) :=
    measurable_trialLog_param r ζ m hGm
  have hInner : StronglyMeasurable (fun θs : Fin k → ReaderDA.Θ p =>
      ∫ h, trialLog r ζ m (siteLog (liftThetaA θs) h) ∂M.field.toMeasure) :=
    hSm.stronglyMeasurable.integral_prod_right' (ν := M.field.toMeasure)
  unfold thetaLaw
  rw [← hpi, integral_map hφ.aemeasurable hInner.aestronglyMeasurable]
  rfl

theorem toNNReal_alpha_mulA (M : Model p) :
    ((M.alpha : ℝ) * (p : ℝ)).toNNReal = M.alpha * (p : ℝ≥0) := by
  rw [show (M.alpha : ℝ) * (p : ℝ) = ((M.alpha * (p : ℝ≥0) : ℝ≥0) : ℝ) by push_cast; ring,
    Real.toNNReal_coe]

theorem integrable_norm_thetaLawA (M : Model p) (hM : Admissible M) :
    Integrable (fun θ : ReaderDA.Θ p => ‖θ‖) (thetaLaw M) :=
  (integrable_map_measure continuous_norm.aestronglyMeasurable
    measurable_fst.aemeasurable).2 hM.interaction_integrable

/-- **A3 (site term).** -/
theorem site_term_eqA (M : Model p) (hM : Admissible M) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) :
    ∫ ω, Real.log (ReaderDA.T0Vs r m ω).toReal
        ∂(ReaderDA.siteLaw p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r (hierA (r + 1) ζ)) =
      ∫ k : ℕ, ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
        ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)
      ∂poissonMeasure (M.alpha * p) := by
  have hθ := integrable_norm_thetaLawA M hM
  have hh := hM.field_integrable
  simp only [log_T0Vs_eq r m hm]
  have hI := integrable_siteIntegrandA (thetaLaw M) M.field.toMeasure (M.alpha : ℝ) r m
    (hierA (r + 1) ζ) hθ hh
  rw [siteLaw_eq_prod] at hI ⊢
  rw [integral_prod _ hI, toNNReal_alpha_mulA]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [integral_section_eqA (thetaLaw M) M.field.toMeasure r m ζ hθ hh k,
    integral_section_eq_frozenA M hM r m ζ k]

/-- The edge integrand after transport. -/
theorem map_edgeLawA (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ] (r : ℕ)
    (ζ : Hierarchy (r + 1)) :
    (ReaderDA.edgeLaw p μθ r (hierA (r + 1) ζ)).map
        (Prod.map id (fun (y : Fin p → (ReaderDA.Lev r).carrier) l => (hierA r).symm (y l))) =
      μθ.prod (Measure.pi fun _ : Fin p => ζ.toMeasure) := by
  have hζ : IsProbabilityMeasure ζ.toMeasure := ζ.2
  have hs : Measurable (fun (y : Fin p → (ReaderDA.Lev r).carrier) l => (hierA r).symm (y l)) :=
    measurable_pi_iff.2 fun l => (hierA r).symm.measurable.comp (measurable_pi_apply _)
  unfold ReaderDA.edgeLaw
  rw [← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id,
    Measure.pi_map_pi (fun _ => (hierA r).symm.measurable.aemeasurable), law_map_hierA_symm]

/-- **A3 (edge term).** -/
theorem edge_term_eqA (M : Model p) (hM : Admissible M) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) :
    ∫ ω, Real.log (ReaderDA.T0Ve r m ω).toReal
        ∂(ReaderDA.edgeLaw p (thetaLaw M) r (hierA (r + 1) ζ)) =
      ∫ theta : InteractionSample p,
        trialLog r ζ m (fun x => Real.log (edge theta.1 x)) ∂M.disorder.toMeasure := by
  have hζ : IsProbabilityMeasure ζ.toMeasure := ζ.2
  have hθ := integrable_norm_thetaLawA M hM
  simp only [log_T0Ve_eq r m hm]
  have hs : Measurable (fun (y : Fin p → (ReaderDA.Lev r).carrier) l => (hierA r).symm (y l)) :=
    measurable_pi_iff.2 fun l => (hierA r).symm.measurable.comp (measurable_pi_apply _)
  have hGe : Measurable (fun z : ReaderDA.Θ p × (Fin p → ℝ) => Real.log (edge z.1 z.2)) := by
    unfold edge q; fun_prop
  have hG : Measurable (fun u : ReaderDA.Θ p × (Fin p → Hierarchy r) =>
      logMean r (fun x => Real.log (edge u.1 x)) m u.2) :=
    measurable_logMean_param r m _ hGe
  have hG' : AEStronglyMeasurable (fun u : ReaderDA.Θ p × (Fin p → Hierarchy r) =>
      logMean r (fun x => Real.log (edge u.1 x)) m u.2)
      ((ReaderDA.edgeLaw p (thetaLaw M) r (hierA (r + 1) ζ)).map
        (Prod.map id (fun (y : Fin p → (ReaderDA.Lev r).carrier) l => (hierA r).symm (y l)))) := by
    rw [map_edgeLawA]; exact hG.aestronglyMeasurable
  have hmap := integral_map (measurable_id.prodMap hs).aemeasurable hG'
  rw [map_edgeLawA] at hmap
  have hc : ∫ ω, edgeIntegrandA r m ω ∂(ReaderDA.edgeLaw p (thetaLaw M) r (hierA (r + 1) ζ)) =
      ∫ u, logMean r (fun x => Real.log (edge u.1 x)) m u.2
        ∂((thetaLaw M).prod (Measure.pi fun _ : Fin p => ζ.toMeasure)) := by
    rw [hmap]; rfl
  rw [hc]
  have hInt : Integrable (fun u : ReaderDA.Θ p × (Fin p → Hierarchy r) =>
      logMean r (fun x => Real.log (edge u.1 x)) m u.2)
      ((thetaLaw M).prod (Measure.pi fun _ : Fin p => ζ.toMeasure)) := by
    refine Integrable.mono' (hθ.comp_fst _) hG.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs]
    exact logMean_abs_le r _ _ (fun x => abs_log_edge_le u.1 x) m u.2
  rw [integral_prod _ hInt]
  have hm2 : Measurable (fun θ : ReaderDA.Θ p =>
      trialLog r ζ m (fun x => Real.log (edge θ x))) :=
    measurable_trialLog_param r ζ m hGe
  change ∫ θ, trialLog r ζ m (fun x => Real.log (edge θ x)) ∂(thetaLaw M) = _
  unfold thetaLaw
  rw [integral_map measurable_fst.aemeasurable hm2.aestronglyMeasurable]

end Terms

/-! ## A4: `Bfun = functional`, `Phi = phi`, `variationalValue = ⨅ Phi` -/

section Final
variable {p : ℕ}

/-- **A4 (L9 for reader A).** Reader A's functional on the transported `ζ`, on the model's data,
is the frozen `functional`. -/
theorem Bfun_hierA_eq_functional (M : Model p) (hM : Admissible M) (r : ℕ)
    (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) :
    ReaderDA.Bfun p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r (hierA (r + 1) ζ) m =
      functional M r ζ m := by
  unfold ReaderDA.Bfun functional
  have hp : 1 ≤ p := by have := hM.arity; omega
  rw [site_term_eqA M hM r ζ m hm, edge_term_eqA M hM r ζ m hm, Nat.cast_sub hp, Nat.cast_one]

theorem Bfun_hierA_eq_functional_of_exponents (M : Model p) (hM : Admissible M) (r : ℕ)
    (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) (hE : Exponents m) :
    ReaderDA.Bfun p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r (hierA (r + 1) ζ) m =
      functional M r ζ m :=
  Bfun_hierA_eq_functional M hM r ζ m fun i => (hE.2 i).1

theorem admissibleA_iff_exponents {r : ℕ} (m : Fin r → ℝ) : ReaderDA.Admissible m ↔ Exponents m :=
  Iff.rfl

/-- For every reader-A state and admissible exponents, `Bfun` is the frozen `functional` at the
pulled-back state. -/
theorem Bfun_eq_functional_symm (M : Model p) (hM : Admissible M) (r : ℕ)
    (ζ' : (ReaderDA.Lev (r + 1)).carrier) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) :
    ReaderDA.Bfun p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' m =
      functional M r ((hierA (r + 1)).symm ζ') m := by
  have := Bfun_hierA_eq_functional M hM r ((hierA (r + 1)).symm ζ') m hm
  rwa [hierA_apply_symm_apply] at this

/-- An `EReal` infimum of real values whose real infimum is `a` (as an `IsGLB`) is `a`. -/
theorem ereal_iInf_coe_of_isGLB_A {ι : Sort*} (f : ι → ℝ) (a : ℝ) (h : IsGLB (Set.range f) a) :
    (⨅ i, (f i : EReal)) = (a : EReal) := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hlb : x ∈ lowerBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact EReal.coe_le_coe_iff.1 (hx2.trans_le (iInf_le _ i)).le
    exact absurd (EReal.coe_lt_coe_iff.1 hx1) (not_lt.2 (h.2 hlb))
  · exact le_iInf fun i => EReal.coe_le_coe_iff.2 (h.1 ⟨i, rfl⟩)

/-- **A4 (L8 for reader A).** Reader A's `Phi_r` on the model's data is the frozen `phi M r`. -/
theorem Phi_eq_phiA (M : Model p) (hM : Admissible M) (r : ℕ) :
    ReaderDA.Phi p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r = ((phi M r : ℝ) : EReal) := by
  unfold ReaderDA.Phi
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hlb : x ∈ lowerBounds {v : ℝ | ∃ (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ),
        Exponents m ∧ v = functional M r ζ m} := by
      rintro v ⟨ζ, m, hE, rfl⟩
      have h1 : (⨅ (ζ' : (ReaderDA.Lev (r + 1)).carrier) (m : Fin r → ℝ)
          (_ : ReaderDA.Admissible m),
          (ReaderDA.Bfun p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r ζ' m : EReal)) ≤
          ((functional M r ζ m : ℝ) : EReal) := by
        rw [← Bfun_hierA_eq_functional_of_exponents M hM r ζ m hE]
        exact iInf_le_of_le (hierA (r + 1) ζ) (iInf_le_of_le m (iInf_le_of_le hE le_rfl))
      exact EReal.coe_le_coe_iff.1 (hx2.trans_le h1).le
    exact absurd (EReal.coe_lt_coe_iff.1 hx1) (not_lt.2 ((phi_isGLB M hM r).2 hlb))
  · refine le_iInf fun ζ' => le_iInf fun m => le_iInf fun hA => ?_
    rw [Bfun_eq_functional_symm M hM r ζ' m fun i => (hA.2 i).1]
    exact EReal.coe_le_coe_iff.2 (phi_le_functional M hM r _ m hA)

/-- **A4.** The frozen `variationalValue` is reader A's `⨅ r, Phi_r` (in `EReal`). -/
theorem variationalValue_eq_iInf_PhiA (M : Model p) (hM : Admissible M) :
    ((variationalValue M : ℝ) : EReal) =
      ⨅ r : ℕ, ReaderDA.Phi p (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r := by
  simp only [Phi_eq_phiA M hM]
  exact (ereal_iInf_coe_of_isGLB_A (phi M) _ (variationalValue_isGLB M hM)).symm

end Final

end ClosureD

#print axioms ClosureD.infinitePi_map_comp_injective
#print axioms ClosureD.log_T0Vs_eq
#print axioms ClosureD.log_T0Ve_eq
#print axioms ClosureD.map_sectionMapA
#print axioms ClosureD.integrable_siteIntegrandA
#print axioms ClosureD.integral_section_eqA
#print axioms ClosureD.site_term_eqA
#print axioms ClosureD.edge_term_eqA
#print axioms ClosureD.Bfun_hierA_eq_functional
#print axioms ClosureD.Bfun_eq_functional_symm
#print axioms ClosureD.ereal_iInf_coe_of_isGLB_A
#print axioms ClosureD.Phi_eq_phiA
#print axioms ClosureD.variationalValue_eq_iInf_PhiA
#print axioms ClosureD.Bfun_hierA_eq_functional_of_exponents
#print axioms ClosureD.integral_section_eq_frozenA
#print axioms ClosureD.map_edgeLawA
