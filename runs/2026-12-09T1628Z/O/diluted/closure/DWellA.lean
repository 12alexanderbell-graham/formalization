import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedA
import Readings.DilutedB
import Closure.DGiry
import Closure.DJunk
import Closure.DModelB
import Closure.DModelA

/-!
# Closure.DWellA: reader A's second claim (`reading_wellposed`), proved outright

`A_wellposed` has exactly the type of `ReaderDA.reading_wellposed` (checked by `rfl` against a
verbatim copy, `Wellposed_Stmt`). Content:

* W1: `log Z_N` is integrable against reader A's `disorder` (from `Closure.DModelA`).
* W2 (`nestT_bounds`): if `a ≤ V ≤ b` pointwise and all exponents are positive, then
  `a ≤ nestT k e V η ≤ b` (lower integrals against probability measures, no measurability needed).
  With `|log V_s| ≤ |h| + Σ_{j<k} B(θ_j)` and `|log V_e| ≤ B(θ)` (DJunk's bounds on the frozen
  `siteLog` and `edge`, which are definitionally reader A's `V_s`, `V_e` up to the factor
  ordering) this gives the trial bounds `e^{-c} ≤ T_0 V ≤ e^{c}`.
* W3 (`measurable_nestT_param`, `measurable_T0Vs`, `measurable_T0Ve`): measurability of the
  power-mean towers for reader A's Borel σ-fields on `Lev r` (DGiry's Giry = Borel, plus
  second countability and pseudo-metrizability of every level, `lev_props`).
* W4: `log (T_0 V_s).toReal` and `log (T_0 V_e).toReal` are integrable (dominated by
  `|h| + Σ_{j<k} B(θ_j)`, resp. `B(θ)`, which are integrable: Poisson mean times `E B`).
-/

namespace ClosureD

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ## W3a: the levels of reader A's hierarchy -/

theorem lev_props : ∀ r : ℕ,
    SecondCountableTopology (ReaderDA.Lev r).carrier ∧
      PseudoMetrizableSpace (ReaderDA.Lev r).carrier
  | 0 => ⟨(inferInstance : SecondCountableTopology ℝ), (inferInstance : PseudoMetrizableSpace ℝ)⟩
  | r + 1 => by
    obtain ⟨h1, h2⟩ := lev_props r
    exact ⟨(inferInstance : SecondCountableTopology (ProbabilityMeasure (ReaderDA.Lev r).carrier)),
      (inferInstance : PseudoMetrizableSpace (ProbabilityMeasure (ReaderDA.Lev r).carrier))⟩

instance lev_secondCountable (r : ℕ) : SecondCountableTopology (ReaderDA.Lev r).carrier :=
  (lev_props r).1

instance lev_pseudoMetrizable (r : ℕ) : PseudoMetrizableSpace (ReaderDA.Lev r).carrier :=
  (lev_props r).2

/-- Parametrized G3 (ℝ≥0∞) for the product of Borel σ-fields on `ProbabilityMeasure X`. -/
theorem measurable_lintegral_pi_param_borel {ι : Type*} [Fintype ι] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [HasOuterApproxClosed X] {Θ : Type*} [MeasurableSpace Θ] {F : Θ × (ι → X) → ℝ≥0∞}
    (hF : Measurable F) :
    @Measurable (Θ × (ι → ProbabilityMeasure X)) ℝ≥0∞
      (@Prod.instMeasurableSpace Θ _ _
        (@MeasurableSpace.pi ι (fun _ => ProbabilityMeasure X) fun _ => borel _)) _
      (fun q => ∫⁻ x, F (q.1, x) ∂(Measure.pi fun i => (q.2 i : Measure X))) := by
  rw [borel_eq_giry]
  let κ : ProbabilityTheory.Kernel (Θ × (ι → ProbabilityMeasure X)) (ι → X) :=
    ⟨fun q => Measure.pi fun i => (q.2 i : Measure X), measurable_measurePi.comp measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun q => (inferInstance :
    IsProbabilityMeasure (Measure.pi fun i => (q.2 i : Measure X)))⟩
  have hF' : Measurable (fun q : (Θ × (ι → ProbabilityMeasure X)) × (ι → X) => F (q.1.1, q.2)) :=
    hF.comp (measurable_fst.fst.prodMk measurable_snd)
  exact hF'.lintegral_kernel_prod_right' (κ := κ)

/-- **W3.** Measurability of reader A's `nestT` in the level-`k` measures (and a parameter). -/
theorem measurable_nestT_param {L : Type} [Fintype L] {Θ : Type*} [MeasurableSpace Θ] :
    ∀ (k : ℕ) (e : Fin k → ℝ) (G : Θ × (L → ℝ) → ℝ≥0∞), Measurable G →
      Measurable (fun q : Θ × (L → (ReaderDA.Lev k).carrier) =>
        ReaderDA.nestT k e (fun x => G (q.1, x)) q.2)
  | 0, e, G, hG => by
    show Measurable (fun q : Θ × (L → (ReaderDA.Lev 0).carrier) => G (q.1, q.2))
    exact hG
  | k + 1, e, G, hG => by
    have ih := measurable_nestT_param k (Fin.tail e) G hG
    have hF : Measurable (fun q : Θ × (L → (ReaderDA.Lev k).carrier) =>
        (ReaderDA.nestT k (Fin.tail e) (fun x => G (q.1, x)) q.2) ^ (e 0)) := ih.pow_const _
    have h := measurable_lintegral_pi_param_borel (X := (ReaderDA.Lev k).carrier) hF
    have h2 := h.pow_const (1 / e 0)
    exact h2

/-! ## W2: the trial bounds -/

/-- **W2.** Constant bounds pass through the power-mean tower (positive exponents). -/
theorem nestT_bounds {L : Type} [Fintype L] : ∀ (k : ℕ) (e : Fin k → ℝ), (∀ i, 0 < e i) →
    ∀ (V : (L → ℝ) → ℝ≥0∞) (a b : ℝ≥0∞), (∀ x, a ≤ V x ∧ V x ≤ b) →
      ∀ η : L → (ReaderDA.Lev k).carrier,
        a ≤ ReaderDA.nestT k e V η ∧ ReaderDA.nestT k e V η ≤ b
  | 0, _, _, V, a, b, hV, η => hV η
  | k + 1, e, he, V, a, b, hV, η => by
    have ih := nestT_bounds k (Fin.tail e) (fun i => he i.succ) V a b hV
    have he0 := he 0
    have hinv : 0 ≤ 1 / e 0 := one_div_nonneg.2 he0.le
    have hcanc : ∀ c : ℝ≥0∞, (c ^ (e 0)) ^ (1 / e 0) = c := fun c => by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel he0.ne', ENNReal.rpow_one]
    show a ≤ (∫⁻ η', (ReaderDA.nestT k (Fin.tail e) V η') ^ (e 0)
        ∂(Measure.pi fun ω => ReaderDA.law (η ω))) ^ (1 / e 0) ∧
      (∫⁻ η', (ReaderDA.nestT k (Fin.tail e) V η') ^ (e 0)
        ∂(Measure.pi fun ω => ReaderDA.law (η ω))) ^ (1 / e 0) ≤ b
    constructor
    · calc a = (∫⁻ _, a ^ (e 0) ∂(Measure.pi fun ω => ReaderDA.law (η ω))) ^ (1 / e 0) := by
            rw [lintegral_const, measure_univ, mul_one, hcanc]
        _ ≤ _ := ENNReal.rpow_le_rpow
            (lintegral_mono fun η' => ENNReal.rpow_le_rpow (ih η').1 he0.le) hinv
    · calc _ ≤ (∫⁻ _, b ^ (e 0) ∂(Measure.pi fun ω => ReaderDA.law (η ω))) ^ (1 / e 0) :=
            ENNReal.rpow_le_rpow
              (lintegral_mono fun η' => ENNReal.rpow_le_rpow (ih η').2 he0.le) hinv
        _ = b := by rw [lintegral_const, measure_univ, mul_one, hcanc]

theorem exp_bounds_of_abs_log_le {y B : ℝ} (hy : 0 < y) (h : |Real.log y| ≤ B) :
    Real.exp (-B) ≤ y ∧ y ≤ Real.exp B := by
  rw [abs_le] at h
  constructor
  · calc Real.exp (-B) ≤ Real.exp (Real.log y) := Real.exp_le_exp.2 h.1
      _ = y := Real.exp_log hy
  · calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
      _ ≤ _ := Real.exp_le_exp.2 h.2

theorem abs_log_toReal_le {T : ℝ≥0∞} {c : ℝ}
    (h : ENNReal.ofReal (Real.exp (-c)) ≤ T ∧ T ≤ ENNReal.ofReal (Real.exp c)) :
    |Real.log T.toReal| ≤ c := by
  have hT : T ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2
  have h1 : Real.exp (-c) ≤ T.toReal := by
    have := ENNReal.toReal_mono hT h.1
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have h2 : T.toReal ≤ Real.exp c := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hpos : 0 < T.toReal := (Real.exp_pos _).trans_le h1
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 h1, (Real.log_le_iff_le_exp hpos).2 h2⟩

section Bounds
variable {p : ℕ}

theorem Ve_eq_edge (θ : ReaderDA.Θ p) (x : Fin p → ℝ) :
    ReaderDA.Ve θ x = OAI.DilutedSpinGlass.edge θ x := rfl

theorem Ve_pos (θ : ReaderDA.Θ p) (x : Fin p → ℝ) : 0 < ReaderDA.Ve θ x := by
  rw [Ve_eq_edge]
  exact Finset.sum_pos (fun s _ => mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun l _ => q_pos _ _)) Finset.univ_nonempty

theorem Ve_bounds (θ : ReaderDA.Θ p) (x : Fin p → ℝ) :
    Real.exp (-ReaderDA.Bθ θ) ≤ ReaderDA.Ve θ x ∧ ReaderDA.Ve θ x ≤ Real.exp (ReaderDA.Bθ θ) := by
  have h := abs_log_edge_le (p := p) θ x
  rw [← Btheta_eq_norm, ← Ve_eq_edge] at h
  exact exp_bounds_of_abs_log_le (Ve_pos θ x) h

theorem Vs_eq (k : ℕ) (θs : ℕ → ReaderDA.Θ p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    ReaderDA.Vs k θs h x =
      (∑ ε : Bool, Real.exp (h * OAI.DilutedSpinGlass.spin ε +
        ∑ j : Fin k, OAI.DilutedSpinGlass.message (θs j) (fun l => x (j, l)) ε)) / 2 := by
  unfold ReaderDA.Vs
  rw [one_div_mul_eq_div]
  rfl

theorem Vs_pos (k : ℕ) (θs : ℕ → ReaderDA.Θ p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    0 < ReaderDA.Vs k θs h x := by
  rw [Vs_eq]
  exact div_pos (Finset.sum_pos (fun ε _ => Real.exp_pos _) Finset.univ_nonempty) two_pos

theorem abs_log_Vs_le (k : ℕ) (θs : ℕ → ReaderDA.Θ p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    |Real.log (ReaderDA.Vs k θs h x)| ≤ |h| + ∑ j ∈ Finset.range k, ReaderDA.Bθ (θs j) := by
  have H := abs_siteLog_le (p := p)
    (fun j : Fin k => ((θs j : OAI.DilutedSpinGlass.Interaction p), (0 : ℝ), (0 : ℝ),
      (0 : Fin p → OAI.DilutedSpinGlass.Spin → ℝ))) h x
  rw [Finset.sum_range]
  simp only [Btheta_eq_norm]
  rw [Vs_eq]
  exact H

theorem Vs_bounds (k : ℕ) (θs : ℕ → ReaderDA.Θ p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    Real.exp (-(|h| + ∑ j ∈ Finset.range k, ReaderDA.Bθ (θs j))) ≤ ReaderDA.Vs k θs h x ∧
      ReaderDA.Vs k θs h x ≤ Real.exp (|h| + ∑ j ∈ Finset.range k, ReaderDA.Bθ (θs j)) :=
  exp_bounds_of_abs_log_le (Vs_pos k θs h x) (abs_log_Vs_le k θs h x)

/-- **W2 for `T_0 V_s`.** -/
theorem T0Vs_bounds (r : ℕ) (m : Fin r → ℝ) (hm : ReaderDA.Admissible m)
    (ω : ℕ × (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier)) :
    ENNReal.ofReal (Real.exp (-(|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, ReaderDA.Bθ (ω.2.1 j))))
        ≤ ReaderDA.T0Vs (p := p) r m ω ∧
      ReaderDA.T0Vs (p := p) r m ω
        ≤ ENNReal.ofReal (Real.exp (|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, ReaderDA.Bθ (ω.2.1 j))) := by
  unfold ReaderDA.T0Vs
  refine nestT_bounds r m (fun i => (hm.2 i).1) _ _ _ (fun x => ?_) _
  have h := Vs_bounds ω.1 ω.2.1 ω.2.2.1 x
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

/-- **W2 for `T_0 V_e`.** -/
theorem T0Ve_bounds (r : ℕ) (m : Fin r → ℝ) (hm : ReaderDA.Admissible m)
    (ω : ReaderDA.Θ p × (Fin p → (ReaderDA.Lev r).carrier)) :
    ENNReal.ofReal (Real.exp (-ReaderDA.Bθ ω.1)) ≤ ReaderDA.T0Ve (p := p) r m ω ∧
      ReaderDA.T0Ve (p := p) r m ω ≤ ENNReal.ofReal (Real.exp (ReaderDA.Bθ ω.1)) := by
  unfold ReaderDA.T0Ve
  refine nestT_bounds r m (fun i => (hm.2 i).1) _ _ _ (fun x => ?_) _
  have h := Ve_bounds ω.1 x
  exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩

end Bounds

/-! ## W3b: measurability of `T_0 V_s`, `T_0 V_e` -/

section Meas
variable {p : ℕ}

theorem measurable_T0Ve (r : ℕ) (m : Fin r → ℝ) :
    Measurable (fun ω : ReaderDA.Θ p × (Fin p → (ReaderDA.Lev r).carrier) =>
      ReaderDA.T0Ve r m ω) := by
  have hG : Measurable (fun z : ReaderDA.Θ p × (Fin p → ℝ) =>
      ENNReal.ofReal (ReaderDA.Ve z.1 z.2)) := by
    unfold ReaderDA.Ve ReaderDA.Cθ ReaderDA.q; fun_prop
  have h := measurable_nestT_param (L := Fin p) r m _ hG
  exact h

theorem measurable_T0Vs (r : ℕ) (m : Fin r → ℝ) :
    Measurable (fun ω : ℕ × (ℕ → ReaderDA.Θ p) × ℝ × (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) =>
      ReaderDA.T0Vs r m ω) := by
  refine measurable_from_prod_countable_right fun k => ?_
  have hG : Measurable (fun z : ((ℕ → ReaderDA.Θ p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
      ENNReal.ofReal (ReaderDA.Vs k z.1.1 z.1.2 z.2)) := by
    unfold ReaderDA.Vs ReaderDA.Uθ ReaderDA.q; fun_prop
  have h := measurable_nestT_param (L := Fin k × Fin (p - 1)) r m _ hG
  have hφ : Measurable (fun y : (ℕ → ReaderDA.Θ p) × ℝ ×
      (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) =>
      ((y.1, y.2.1), fun jl : Fin k × Fin (p - 1) => y.2.2 (jl.1.val, jl.2))) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk
      (measurable_pi_iff.2 fun jl => (measurable_pi_apply _).comp measurable_snd.snd)
  have h2 := h.comp hφ
  exact h2

end Meas

/-! ## W4: integrability -/

section Integr
variable {p : ℕ}

/-- `ω ↦ Σ_{j < k} B(θ_j)` is integrable under `Poisson ⊗ (⊗_ℕ μθ) ⊗ ν`. -/
theorem integrable_poisson_sum_B {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (r : ℝ≥0) (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (hB : Integrable (fun θ : ReaderDA.Θ p => ReaderDA.Bθ θ) μθ) :
    Integrable (fun ω : ℕ × ((ℕ → ReaderDA.Θ p) × Y) =>
        ∑ j ∈ Finset.range ω.1, ReaderDA.Bθ (ω.2.1 j))
      ((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => μθ).prod ν)) := by
  have hmj : ∀ j : ℕ, Measurable (fun x : ℕ → ReaderDA.Θ p => x j) := fun j =>
    measurable_pi_apply j
  have hBj : ∀ j : ℕ, Integrable (fun θs : ℕ → ReaderDA.Θ p => ReaderDA.Bθ (θs j))
      (Measure.infinitePi fun _ : ℕ => μθ) := by
    intro j
    have h1 : Integrable (fun θ : ReaderDA.Θ p => ReaderDA.Bθ θ)
        ((Measure.infinitePi fun _ : ℕ => μθ).map (fun x => x j)) := by
      rw [Measure.infinitePi_map_eval]; exact hB
    exact (integrable_map_measure measurable_Btheta.aestronglyMeasurable
      (hmj j).aemeasurable).1 h1
  have hj : ∀ j : ℕ, ∫ y : (ℕ → ReaderDA.Θ p) × Y, ReaderDA.Bθ (y.1 j)
      ∂((Measure.infinitePi fun _ : ℕ => μθ).prod ν) = ∫ θ, ReaderDA.Bθ θ ∂μθ := by
    intro j
    rw [integral_fun_fst (fun θs : ℕ → ReaderDA.Θ p => ReaderDA.Bθ (θs j)), probReal_univ,
      one_smul]
    have := integral_map (μ := Measure.infinitePi fun _ : ℕ => μθ)
      (hmj j).aemeasurable (measurable_Btheta (p := p)).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at this
    exact this.symm
  have hsec : ∀ k : ℕ, ∫ y : (ℕ → ReaderDA.Θ p) × Y,
      ‖∑ j ∈ Finset.range k, ReaderDA.Bθ (y.1 j)‖
      ∂((Measure.infinitePi fun _ : ℕ => μθ).prod ν) = k * ∫ θ, ReaderDA.Bθ θ ∂μθ := by
    intro k
    have hn : ∀ y : (ℕ → ReaderDA.Θ p) × Y, ‖∑ j ∈ Finset.range k, ReaderDA.Bθ (y.1 j)‖ =
        ∑ j ∈ Finset.range k, ReaderDA.Bθ (y.1 j) := fun y =>
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => Btheta_nonneg _)
    simp_rw [hn]
    rw [integral_finset_sum _ fun j _ => (hBj j).comp_fst _]
    simp only [hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmeas : Measurable (fun ω : ℕ × ((ℕ → ReaderDA.Θ p) × Y) =>
      ∑ j ∈ Finset.range ω.1, ReaderDA.Bθ (ω.2.1 j)) :=
    measurable_from_prod_countable_right fun k => by
      have hs : Measurable (fun y : (ℕ → ReaderDA.Θ p) × Y =>
          ∑ j ∈ Finset.range k, ReaderDA.Bθ (y.1 j)) :=
        Finset.measurable_sum _ fun j _ => measurable_Btheta.comp ((hmj j).comp measurable_fst)
      exact hs
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun k => ?_, ?_⟩
  · have := integrable_finset_sum (Finset.range k) fun j _ => (hBj j).comp_fst ν
    exact this
  · refine ((integrable_poisson_id r).mul_const (∫ θ, ReaderDA.Bθ θ ∂μθ)).congr
      (Eventually.of_forall fun k => ?_)
    exact (hsec k).symm

/-- **W4 for `T_0 V_s`.** -/
theorem integrable_log_T0Vs (α : ℝ) (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hB : Integrable (fun θ : ReaderDA.Θ p => ReaderDA.Bθ θ) μθ)
    (hh : Integrable (fun x : ℝ => |x|) μh) (r : ℕ) (ζ : (ReaderDA.Lev (r + 1)).carrier)
    (m : Fin r → ℝ) (hm : ReaderDA.Admissible m) :
    Integrable (fun ω => Real.log (ReaderDA.T0Vs (p := p) r m ω).toReal)
      (ReaderDA.siteLaw p α μθ μh r ζ) := by
  have G1 : Integrable (fun ω : ℕ × (ℕ → ReaderDA.Θ p) × ℝ ×
      (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) => |ω.2.2.1|)
      (ReaderDA.siteLaw p α μθ μh r ζ) :=
    ((hh.comp_fst _).comp_snd _).comp_snd _
  have G2 : Integrable (fun ω : ℕ × (ℕ → ReaderDA.Θ p) × ℝ ×
      (ℕ × Fin (p - 1) → (ReaderDA.Lev r).carrier) =>
        ∑ j ∈ Finset.range ω.1, ReaderDA.Bθ (ω.2.1 j))
      (ReaderDA.siteLaw p α μθ μh r ζ) :=
    integrable_poisson_sum_B _ _ μθ hB
  refine (G1.add G2).mono'
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (measurable_T0Vs r m))).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact abs_log_toReal_le (T0Vs_bounds r m hm ω)

/-- **W4 for `T_0 V_e`.** -/
theorem integrable_log_T0Ve (μθ : Measure (ReaderDA.Θ p)) [IsProbabilityMeasure μθ]
    (hB : Integrable (fun θ : ReaderDA.Θ p => ReaderDA.Bθ θ) μθ) (r : ℕ)
    (ζ : (ReaderDA.Lev (r + 1)).carrier) (m : Fin r → ℝ) (hm : ReaderDA.Admissible m) :
    Integrable (fun ω => Real.log (ReaderDA.T0Ve (p := p) r m ω).toReal)
      (ReaderDA.edgeLaw p μθ r ζ) := by
  have G : Integrable (fun ω : ReaderDA.Θ p × (Fin p → (ReaderDA.Lev r).carrier) =>
      ReaderDA.Bθ ω.1) (ReaderDA.edgeLaw p μθ r ζ) := hB.comp_fst _
  refine G.mono'
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (measurable_T0Ve r m))).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs]
  exact abs_log_toReal_le (T0Ve_bounds r m hm ω)

end Integr

/-! ## The second claim of reader A -/

open ReaderDA in
/-- Verbatim copy of the statement of `ReaderDA.reading_wellposed`. -/
def Wellposed_Stmt : Prop :=
  ∀ (p : ℕ) (hp2 : 2 ≤ p) (α : ℝ) (hα : 0 < α)
    (μθ : Measure (Θ p)) [IsProbabilityMeasure μθ] (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hint : Integrability μθ μh),
    (∀ n : ℕ, Integrable (fun ω => Real.log (Z ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
        (disorder p α μθ μh (n + 1))) ∧
    ∀ (r : ℕ) (ζ : (Lev (r + 1)).carrier) (m : Fin r → ℝ), Admissible m →
      (∀ ω, ENNReal.ofReal (Real.exp (-(|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, Bθ (ω.2.1 j))))
              ≤ T0Vs (p := p) r m ω ∧
            T0Vs (p := p) r m ω
              ≤ ENNReal.ofReal (Real.exp (|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, Bθ (ω.2.1 j)))) ∧
      (∀ ω, ENNReal.ofReal (Real.exp (-Bθ ω.1)) ≤ T0Ve (p := p) r m ω ∧
            T0Ve (p := p) r m ω ≤ ENNReal.ofReal (Real.exp (Bθ ω.1))) ∧
      Integrable (fun ω => Real.log (T0Vs r m ω).toReal) (siteLaw p α μθ μh r ζ) ∧
      Integrable (fun ω => Real.log (T0Ve r m ω).toReal) (edgeLaw p μθ r ζ)

/-- Fidelity: `Wellposed_Stmt` is exactly the type of reader A's second claim. -/
theorem A_wellposed_type_check : Wellposed_Stmt = type_of% @ReaderDA.reading_wellposed := rfl

open ReaderDA in
/-- **Reader A's second claim (`reading_wellposed`), proved.** -/
theorem A_wellposed (p : ℕ) (hp2 : 2 ≤ p) (α : ℝ) (hα : 0 < α)
    (μθ : Measure (Θ p)) [IsProbabilityMeasure μθ] (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hint : Integrability μθ μh) :
    (∀ n : ℕ, Integrable (fun ω => Real.log (Z ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
        (disorder p α μθ μh (n + 1))) ∧
    ∀ (r : ℕ) (ζ : (Lev (r + 1)).carrier) (m : Fin r → ℝ), Admissible m →
      (∀ ω, ENNReal.ofReal (Real.exp (-(|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, Bθ (ω.2.1 j))))
              ≤ T0Vs (p := p) r m ω ∧
            T0Vs (p := p) r m ω
              ≤ ENNReal.ofReal (Real.exp (|ω.2.2.1| + ∑ j ∈ Finset.range ω.1, Bθ (ω.2.1 j)))) ∧
      (∀ ω, ENNReal.ofReal (Real.exp (-Bθ ω.1)) ≤ T0Ve (p := p) r m ω ∧
            T0Ve (p := p) r m ω ≤ ENNReal.ofReal (Real.exp (Bθ ω.1))) ∧
      Integrable (fun ω => Real.log (T0Vs r m ω).toReal) (siteLaw p α μθ μh r ζ) ∧
      Integrable (fun ω => Real.log (T0Ve r m ω).toReal) (edgeLaw p μθ r ζ) := by
  have hB : Integrable (fun θ : ReaderDA.Θ p => ReaderDA.Bθ θ) μθ :=
    ((integrability_iff μθ μh).1 hint).1
  have hh : Integrable (fun x : ℝ => |x|) μh := ((integrability_iff μθ μh).1 hint).2
  exact ⟨fun n => integrable_logZ_A_of_integrability μθ μh α (n + 1) hint,
    fun r ζ m hm => ⟨T0Vs_bounds r m hm, T0Ve_bounds r m hm,
      integrable_log_T0Vs α μθ μh hB hh r ζ m hm, integrable_log_T0Ve μθ hB r ζ m hm⟩⟩

/-- `A_wellposed` proves `Wellposed_Stmt`, hence the exact type of `reading_wellposed`. -/
theorem A_wellposed_stmt : Wellposed_Stmt := @A_wellposed

theorem A_wellposed_exact : type_of% @ReaderDA.reading_wellposed := @A_wellposed

end ClosureD

#print axioms ClosureD.lev_props
#print axioms ClosureD.measurable_nestT_param
#print axioms ClosureD.nestT_bounds
#print axioms ClosureD.T0Vs_bounds
#print axioms ClosureD.T0Ve_bounds
#print axioms ClosureD.measurable_T0Vs
#print axioms ClosureD.measurable_T0Ve
#print axioms ClosureD.integrable_poisson_sum_B
#print axioms ClosureD.integrable_log_T0Vs
#print axioms ClosureD.integrable_log_T0Ve
#print axioms ClosureD.A_wellposed_type_check
#print axioms ClosureD.A_wellposed
#print axioms ClosureD.A_wellposed_stmt
#print axioms ClosureD.A_wellposed_exact
