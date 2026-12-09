import Mathlib
import ComparatorChallenges.DilutedSpin

/-!
# Closure.DJunk: the infima in `OAI.DilutedSpinGlass.mezard_parisi` are genuine

For an admissible model `M` (only `interaction_integrable` and `field_integrable` are used):

* `logMean` / `trialLog` of a function bounded by `c` are bounded by `c`, for EVERY exponent
  vector (junk values `log 0 = 0` and `x / 0 = 0` included);
* the integrands `siteLog` and `log ∘ edge` are bounded by `|h| + ∑ ‖θⱼ‖` and `‖θ‖`;
* `functional M r ζ m` is bounded in absolute value by a constant `functionalBound M`
  independent of `r, ζ, m`;
* the set in `phi M r` is nonempty and bounded below, so `phi M r` is its greatest lower
  bound (`phi_isGLB`), and `Set.range (phi M)` is bounded below, so `variationalValue M`
  is its greatest lower bound (`variationalValue_isGLB`);
* `|pressure M N| ≤ log 2 + E|h| + α E‖θ‖` for all `N`.
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology Nat

/-- Use literally the Borel sigma-field of the weak topology at each level,
as stipulated in model.tex. -/
local instance instMeasurableSpaceCarrier_challenge (X : TopCat) : MeasurableSpace X := borel X
local instance instBorelSpaceCarrier_challenge (X : TopCat) : BorelSpace X := ⟨rfl⟩

/-! ## J1: `logMean` and `trialLog` -/

theorem logMean_abs_le {ι : Type} [Fintype ι] (r : ℕ) (g : (ι → ℝ) → ℝ) (c : ℝ)
    (hg : ∀ x, |g x| ≤ c) : ∀ (m : Fin r → ℝ) (η : ι → Hierarchy r),
    |logMean r g m η| ≤ c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hg 0)
  induction r with
  | zero => intro m η; exact hg η
  | succ r ih =>
    intro m η
    rw [logMean]
    have hη : ∀ i, IsProbabilityMeasure ((η i).toMeasure) := fun i => (η i).2
    set μ := Measure.pi (fun i => (η i).toMeasure)
    have hμ : IsProbabilityMeasure μ := by infer_instance
    set F := fun x => Real.exp (m 0 * logMean r g (fun i => m i.succ) x) with hFdef
    have hF : ∀ x, |m 0 * logMean r g (fun i => m i.succ) x| ≤ |m 0| * c := by
      intro x
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ih _ x) (abs_nonneg _)
    have key : |Real.log (∫ x, F x ∂μ)| ≤ |m 0| * c := by
      by_cases hi : Integrable F μ
      · have lo : Real.exp (-(|m 0| * c)) ≤ ∫ x, F x ∂μ := by
          have := integral_mono (integrable_const (Real.exp (-(|m 0| * c)))) hi
            (fun x => Real.exp_le_exp.2 (neg_le_of_abs_le (hF x)))
          simpa using this
        have up : ∫ x, F x ∂μ ≤ Real.exp (|m 0| * c) := by
          have := integral_mono hi (integrable_const (Real.exp (|m 0| * c)))
            (fun x => Real.exp_le_exp.2 (le_of_abs_le (hF x)))
          simpa using this
        have pos : 0 < ∫ x, F x ∂μ := (Real.exp_pos _).trans_le lo
        rw [abs_le]
        exact ⟨(Real.le_log_iff_exp_le pos).2 lo, (Real.log_le_iff_le_exp pos).2 up⟩
      · rw [integral_undef hi]
        simp only [Real.log_zero, abs_zero]
        positivity
    rcases eq_or_ne (m 0) 0 with h0 | h0
    · simp [h0, hc]
    · rw [abs_div, div_le_iff₀ (abs_pos.2 h0)]
      linarith [key]

theorem trialLog_abs_le {ι : Type} [Fintype ι] (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (g : (ι → ℝ) → ℝ) (c : ℝ) (hg : ∀ x, |g x| ≤ c) :
    |trialLog r ζ m g| ≤ c := by
  unfold trialLog
  have hζ : IsProbabilityMeasure ζ.toMeasure := ζ.2
  have := norm_integral_le_of_norm_le_const
    (μ := Measure.pi (fun _ : ι => ζ.toMeasure)) (f := fun eta => logMean r g m eta) (C := c)
    (Eventually.of_forall fun eta => by
      simpa [Real.norm_eq_abs] using logMean_abs_le r g c hg m eta)
  simpa [Real.norm_eq_abs] using this

/-! ## J2: the two integrands -/

theorem abs_log_wsum_le {α : Type*} [Fintype α] (w a : α → ℝ) (B : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (ha : ∀ i, |a i| ≤ B) :
    |Real.log (∑ i, Real.exp (a i) * w i)| ≤ B := by
  have lo : Real.exp (-B) ≤ ∑ i, Real.exp (a i) * w i := by
    calc Real.exp (-B) = ∑ i, Real.exp (-B) * w i := by rw [← Finset.mul_sum, hs, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_of_abs_le (ha i))) (hw i)
  have up : ∑ i, Real.exp (a i) * w i ≤ Real.exp B := by
    calc _ ≤ ∑ i, Real.exp B * w i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_of_abs_le (ha i))) (hw i)
    _ = Real.exp B := by rw [← Finset.mul_sum, hs, mul_one]
  have pos := (Real.exp_pos _).trans_le lo
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le pos).2 lo, (Real.log_le_iff_le_exp pos).2 up⟩

theorem q_pos (x : ℝ) (s : Spin) : 0 < q x s := by
  unfold q
  have := Real.cosh_pos x
  positivity

theorem q_sum (x : ℝ) : ∑ s : Spin, q x s = 1 := by
  have := Real.cosh_pos x
  simp only [q, Fintype.sum_bool, spin, ite_true, Bool.false_eq_true, ite_false]
  rw [Real.cosh_eq]
  field_simp

theorem prod_q_sum {n : ℕ} (x : Fin n → ℝ) : ∑ s : Fin n → Spin, ∏ l, q (x l) (s l) = 1 := by
  rw [← Fintype.prod_sum (fun l b => q (x l) b)]
  simp only [q_sum, Finset.prod_const_one]

theorem abs_message_le {p : ℕ} (θ : Interaction p) (x : Fin (p - 1) → ℝ) (ε : Spin) :
    |message θ x ε| ≤ ‖θ‖ := by
  unfold message
  have h1 := abs_log_wsum_le (fun s : Fin (p - 1) → Spin => ∏ l, q (x l) (s l))
    (fun s => θ (appendSpin s ε)) ‖θ‖
    (fun s => Finset.prod_nonneg fun l _ => (q_pos _ _).le) (prod_q_sum x)
    (fun s => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm θ _)
  exact h1

theorem abs_log_edge_le {p : ℕ} (θ : Interaction p) (x : Fin p → ℝ) :
    |Real.log (edge θ x)| ≤ ‖θ‖ := by
  unfold edge
  have h1 := abs_log_wsum_le (fun s : Fin p → Spin => ∏ l, q (x l) (s l)) θ ‖θ‖
    (fun s => Finset.prod_nonneg fun l _ => (q_pos _ _).le) (prod_q_sum x)
    (fun s => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm θ _)
  exact h1

theorem abs_siteLog_le {p k : ℕ} (theta : Fin k → InteractionSample p) (h : ℝ)
    (x : (Fin k × Fin (p - 1)) → ℝ) :
    |siteLog theta h x| ≤ |h| + ∑ j, ‖(theta j).1‖ := by
  unfold siteLog
  rw [Finset.sum_div]
  simp_rw [div_eq_mul_inv]
  refine abs_log_wsum_le (fun _ => (2 : ℝ)⁻¹) _ _ (fun _ => by norm_num)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool]; norm_num) ?_
  intro ε
  calc |h * spin ε + ∑ j, message (theta j).1 (fun l => x (j, l)) ε|
      ≤ |h * spin ε| + |∑ j, message (theta j).1 (fun l => x (j, l)) ε| := abs_add_le _ _
    _ ≤ |h| + ∑ j, ‖(theta j).1‖ := by
      refine add_le_add (by cases ε <;> simp [spin]) ?_
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => abs_message_le _ _ _)

/-! ## Integration helpers -/

theorem abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f G : α → ℝ} (hG : Integrable G μ) (h : ∀ x, |f x| ≤ G x) :
    |∫ x, f x ∂μ| ≤ ∫ x, G x ∂μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ?_
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hG
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)

theorem integrable_sum_eval {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x : Fin n → X => ∑ i, f (x i)) (Measure.pi fun _ => μ) :=
  integrable_finsetSum _ fun _ _ => integrable_comp_eval (μ := fun _ => μ) hf

theorem integral_sum_eval {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x : Fin n → X, ∑ i, f (x i) ∂(Measure.pi fun _ => μ) = n * ∫ x, f x ∂μ := by
  rw [integral_finsetSum _ fun _ _ => integrable_comp_eval (μ := fun _ => μ) hf]
  rw [Finset.sum_congr rfl fun i _ =>
    integral_comp_eval (μ := fun _ => μ) (i := i) hf.aestronglyMeasurable]
  simp

/-- The Poisson mean, which Mathlib at the pin does not provide. -/
theorem hasSum_poisson_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n ! * n) r := by
  have h1 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  convert h1 using 1
  · funext n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · ring

theorem integrable_poisson_id (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa [Real.norm_eq_abs] using (hasSum_poisson_mean r).summable

theorem integral_poisson_id (r : ℝ≥0) :
    ∫ k, (k : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure' (integrable_poisson_id r)]
  simp only [smul_eq_mul]
  exact (hasSum_poisson_mean r).tsum_eq

theorem integrable_poisson_affine (r : ℝ≥0) (a b : ℝ) :
    Integrable (fun k : ℕ => a + k * b) (poissonMeasure r) :=
  (integrable_const a).add ((integrable_poisson_id r).mul_const b)

theorem integral_poisson_affine (r : ℝ≥0) (a b : ℝ) :
    ∫ k, (a + k * b) ∂poissonMeasure r = a + r * b := by
  rw [integral_add (integrable_const _) ((integrable_poisson_id r).mul_const b),
    integral_mul_const, integral_poisson_id]
  simp

/-! ## J3: `functional`, `phi`, `variationalValue` -/

/-- `E|h|`. -/
noncomputable def fieldMean {p : ℕ} (M : Model p) : ℝ := ∫ h, |h| ∂M.field.toMeasure

/-- `E‖θ‖` (sup norm). -/
noncomputable def interactionMean {p : ℕ} (M : Model p) : ℝ :=
  ∫ z, ‖z.1‖ ∂M.disorder.toMeasure

/-- The uniform bound on `|functional M r ζ m|`. -/
noncomputable def functionalBound {p : ℕ} (M : Model p) : ℝ :=
  Real.log 2 + (fieldMean M + (M.alpha : ℝ) * p * interactionMean M) +
    (M.alpha : ℝ) * ((p - 1 : ℕ) : ℝ) * interactionMean M

theorem abs_functional_le {p : ℕ} (M : Model p)
    (hD : Integrable (fun z : InteractionSample p => ‖z.1‖) M.disorder.toMeasure)
    (hF : Integrable (fun h : ℝ => |h|) M.field.toMeasure)
    (r : ℕ) (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) :
    |functional M r ζ m| ≤ functionalBound M := by
  -- site term, innermost (field) integral
  have hA1 : ∀ (k : ℕ) (theta : Fin k → InteractionSample p),
      |∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure| ≤
        fieldMean M + ∑ j, ‖(theta j).1‖ := by
    intro k theta
    refine (abs_integral_le_of_abs_le (G := fun h => |h| + ∑ j, ‖(theta j).1‖)
      (hF.add (integrable_const _))
      (fun h => trialLog_abs_le r ζ m _ _ (abs_siteLog_le theta h))).trans_eq ?_
    rw [integral_add hF (integrable_const _)]
    simp [fieldMean]
  -- site term, disorder integral
  have hA2 : ∀ k : ℕ,
      |∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
        ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)| ≤
        fieldMean M + k * interactionMean M := by
    intro k
    refine (abs_integral_le_of_abs_le
      (G := fun theta : Fin k → InteractionSample p => fieldMean M + ∑ j, ‖(theta j).1‖)
      ((integrable_const _).add (integrable_sum_eval _ hD)) (hA1 k)).trans_eq ?_
    rw [integral_add (integrable_const _) (integrable_sum_eval _ hD), integral_sum_eval _ hD]
    simp [interactionMean]
  -- site term, Poisson integral
  have hA : |∫ k : ℕ,
      ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
      ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)
    ∂poissonMeasure (M.alpha * p)| ≤ fieldMean M + (M.alpha : ℝ) * p * interactionMean M := by
    refine (abs_integral_le_of_abs_le (integrable_poisson_affine _ _ _) hA2).trans_eq ?_
    rw [integral_poisson_affine]
    push_cast
    ring
  -- edge term
  have hE : |∫ theta : InteractionSample p,
      trialLog r ζ m (fun x => Real.log (edge theta.1 x)) ∂M.disorder.toMeasure| ≤
      interactionMean M :=
    abs_integral_le_of_abs_le hD
      (fun theta => trialLog_abs_le r ζ m _ _ (abs_log_edge_le theta.1))
  have hα : (0 : ℝ) ≤ (M.alpha : ℝ) * ((p - 1 : ℕ) : ℝ) := by positivity
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold functional functionalBound
  set A := ∫ k : ℕ,
      ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
      ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)
    ∂poissonMeasure (M.alpha * p)
  set E := ∫ theta : InteractionSample p,
      trialLog r ζ m (fun x => Real.log (edge theta.1 x)) ∂M.disorder.toMeasure
  have hE' : |(M.alpha : ℝ) * ((p - 1 : ℕ) : ℝ) * E| ≤
      (M.alpha : ℝ) * ((p - 1 : ℕ) : ℝ) * interactionMean M := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left hE hα
  calc |Real.log 2 + A - (M.alpha : ℝ) * ((p - 1 : ℕ) : ℝ) * E|
      ≤ |Real.log 2| + |A| + |(M.alpha : ℝ) * ((p - 1 : ℕ) : ℝ) * E| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by rw [abs_of_nonneg hlog]; linarith

theorem hierarchy_nonempty : ∀ r : ℕ, Nonempty (Hierarchy r)
  | 0 => by
    show Nonempty ℝ
    exact ⟨0⟩
  | r + 1 => by
    have := hierarchy_nonempty r
    show Nonempty (ProbabilityMeasure (Hierarchy r))
    exact ⟨⟨Measure.dirac (Classical.arbitrary (Hierarchy r)), inferInstance⟩⟩

/-- The explicit exponents `m i = (i+1)/(r+1)`. -/
theorem exponents_exist (r : ℕ) : Exponents (fun i : Fin r => ((i : ℝ) + 1) / (r + 1)) := by
  refine ⟨fun a b hab => ?_, fun i => ⟨by positivity, ?_⟩⟩
  · have : (a : ℝ) < b := by exact_mod_cast hab
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]
    have : (i : ℝ) < r := by exact_mod_cast i.isLt
    linarith

/-- The set whose `sInf` is `phi M r` (verbatim from the frozen definition). -/
def phiSet {p : ℕ} (M : Model p) (r : ℕ) : Set ℝ :=
  {v : ℝ | ∃ (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ), Exponents m ∧ v = functional M r ζ m}

theorem phi_eq {p : ℕ} (M : Model p) (r : ℕ) : phi M r = sInf (phiSet M r) := rfl

theorem phiSet_nonempty {p : ℕ} (M : Model p) (r : ℕ) : (phiSet M r).Nonempty := by
  have := hierarchy_nonempty (r + 1)
  exact ⟨_, Classical.arbitrary _, _, exponents_exist r, rfl⟩

theorem phiSet_bounds {p : ℕ} (M : Model p) (hM : Admissible M) (r : ℕ) :
    ∀ v ∈ phiSet M r, -functionalBound M ≤ v ∧ v ≤ functionalBound M := by
  rintro v ⟨ζ, m, -, rfl⟩
  exact abs_le.1 (abs_functional_le M hM.interaction_integrable hM.field_integrable r ζ m)

theorem phiSet_bddBelow {p : ℕ} (M : Model p) (hM : Admissible M) (r : ℕ) :
    BddBelow (phiSet M r) :=
  ⟨-functionalBound M, fun v hv => (phiSet_bounds M hM r v hv).1⟩

/-- `phi M r` is the true infimum of its set. -/
theorem phi_isGLB {p : ℕ} (M : Model p) (hM : Admissible M) (r : ℕ) :
    IsGLB {v : ℝ | ∃ (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ),
      Exponents m ∧ v = functional M r ζ m} (phi M r) :=
  isGLB_csInf (phiSet_nonempty M r) (phiSet_bddBelow M hM r)

theorem phi_le_functional {p : ℕ} (M : Model p) (hM : Admissible M) (r : ℕ)
    (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) (hm : Exponents m) :
    phi M r ≤ functional M r ζ m :=
  csInf_le (phiSet_bddBelow M hM r) ⟨ζ, m, hm, rfl⟩

theorem abs_phi_le {p : ℕ} (M : Model p) (hM : Admissible M) (r : ℕ) :
    |phi M r| ≤ functionalBound M := by
  rw [abs_le]
  constructor
  · exact (phi_isGLB M hM r).2 fun v hv => (phiSet_bounds M hM r v hv).1
  · obtain ⟨v, hv⟩ := phiSet_nonempty M r
    exact (csInf_le (phiSet_bddBelow M hM r) hv).trans (phiSet_bounds M hM r v hv).2

theorem phi_range_bddBelow {p : ℕ} (M : Model p) (hM : Admissible M) :
    BddBelow (Set.range (phi M)) :=
  ⟨-functionalBound M, by rintro _ ⟨r, rfl⟩; exact (abs_le.1 (abs_phi_le M hM r)).1⟩

/-- `variationalValue M` is the true infimum of `phi M`. -/
theorem variationalValue_isGLB {p : ℕ} (M : Model p) (hM : Admissible M) :
    IsGLB (Set.range (phi M)) (variationalValue M) :=
  isGLB_ciInf (phi_range_bddBelow M hM)

theorem variationalValue_le_phi {p : ℕ} (M : Model p) (hM : Admissible M) (r : ℕ) :
    variationalValue M ≤ phi M r :=
  ciInf_le (phi_range_bddBelow M hM) r

theorem abs_variationalValue_le {p : ℕ} (M : Model p) (hM : Admissible M) :
    |variationalValue M| ≤ functionalBound M := by
  rw [abs_le]
  exact ⟨le_ciInf fun r => (abs_le.1 (abs_phi_le M hM r)).1,
    (variationalValue_le_phi M hM 0).trans (abs_le.1 (abs_phi_le M hM 0)).2⟩

/-! ## J4: `pressure` -/

theorem abs_logWeight_le {p N k : ℕ} (theta : Fin k → InteractionSample p)
    (h : Fin N → ℝ) (indices : Fin k → Fin p → Fin N) (σ : Fin N → Spin) :
    |logWeight theta h indices σ| ≤ ∑ j, ‖(theta j).1‖ + ∑ i, |h i| := by
  unfold logWeight
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (theta j).1 _)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; cases σ i <;> simp [spin])

theorem abs_logPartition_le {p N k : ℕ} (theta : Fin k → InteractionSample p)
    (h : Fin N → ℝ) (indices : Fin k → Fin p → Fin N) :
    |logPartition theta h indices| ≤ N * Real.log 2 + (∑ j, ‖(theta j).1‖ + ∑ i, |h i|) := by
  unfold logPartition
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  have hsplit : ∑ σ : Fin N → Spin, Real.exp (logWeight theta h indices σ) =
      2 ^ N * ∑ σ : Fin N → Spin, Real.exp (logWeight theta h indices σ) * (2 ^ N)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    field_simp
  have hw : ∑ _σ : Fin N → Spin, ((2 : ℝ) ^ N)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have key := abs_log_wsum_le (fun _ : Fin N → Spin => ((2 : ℝ) ^ N)⁻¹)
    (fun σ => logWeight theta h indices σ) _ (fun _ => by positivity) hw
    (abs_logWeight_le theta h indices)
  have hpos : 0 < ∑ σ : Fin N → Spin, Real.exp (logWeight theta h indices σ) * (2 ^ N)⁻¹ :=
    Finset.sum_pos (fun σ _ => by positivity) Finset.univ_nonempty
  rw [hsplit, Real.log_mul h2.ne' hpos.ne', Real.log_pow]
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have : (0 : ℝ) ≤ N * Real.log 2 := by positivity
  calc |(N : ℝ) * Real.log 2 + Real.log (∑ σ : Fin N → Spin,
        Real.exp (logWeight theta h indices σ) * (2 ^ N)⁻¹)|
      ≤ |(N : ℝ) * Real.log 2| + |Real.log (∑ σ : Fin N → Spin,
        Real.exp (logWeight theta h indices σ) * (2 ^ N)⁻¹)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg this]; linarith

theorem abs_avg_le {α : Type*} [Fintype α] (L : α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hL : ∀ a, |L a| ≤ B) : |(∑ a, L a) / (Fintype.card α : ℝ)| ≤ B := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0, hB]
  · have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ a, L a| ≤ ∑ a, |L a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => hL a
      _ = B * Fintype.card α := by simp [mul_comm]

/-- `F_N` is finite and uniformly bounded: `|pressure M N| ≤ log 2 + E|h| + α E‖θ‖`. -/
theorem abs_pressure_le {p : ℕ} (M : Model p)
    (hD : Integrable (fun z : InteractionSample p => ‖z.1‖) M.disorder.toMeasure)
    (hF : Integrable (fun h : ℝ => |h|) M.field.toMeasure) (N : ℕ) :
    |pressure M N| ≤ Real.log 2 + fieldMean M + (M.alpha : ℝ) * interactionMean M := by
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc0 : 0 ≤ fieldMean M := integral_nonneg fun _ => abs_nonneg _
  have hc1 : 0 ≤ interactionMean M := integral_nonneg fun _ => norm_nonneg _
  -- field integral
  have h1 : ∀ (k : ℕ) (theta : Fin k → InteractionSample p),
      |∫ h : Fin N → ℝ,
        ((∑ indices : Fin k → Fin p → Fin N, logPartition theta h indices) /
          (Fintype.card (Fin k → Fin p → Fin N) : ℝ))
        ∂Measure.pi (fun _ : Fin N => M.field.toMeasure)| ≤
        (N * Real.log 2 + ∑ j, ‖(theta j).1‖) + N * fieldMean M := by
    intro k theta
    refine (abs_integral_le_of_abs_le
      (G := fun h : Fin N → ℝ => (N * Real.log 2 + ∑ j, ‖(theta j).1‖) + ∑ i, |h i|)
      ((integrable_const _).add (integrable_sum_eval _ hF)) (fun h => ?_)).trans_eq ?_
    · refine abs_avg_le _ _ (by positivity) fun indices => ?_
      exact (abs_logPartition_le theta h indices).trans_eq (by ring)
    · rw [integral_add (integrable_const _) (integrable_sum_eval _ hF), integral_sum_eval _ hF]
      simp [fieldMean]
  -- disorder integral
  have h2 : ∀ k : ℕ,
      |∫ theta : Fin k → InteractionSample p,
        ∫ h : Fin N → ℝ,
          ((∑ indices : Fin k → Fin p → Fin N, logPartition theta h indices) /
            (Fintype.card (Fin k → Fin p → Fin N) : ℝ))
        ∂Measure.pi (fun _ : Fin N => M.field.toMeasure)
      ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)| ≤
        (N * Real.log 2 + N * fieldMean M) + k * interactionMean M := by
    intro k
    refine (abs_integral_le_of_abs_le
      (G := fun theta : Fin k → InteractionSample p =>
        (N * Real.log 2 + N * fieldMean M) + ∑ j, ‖(theta j).1‖)
      ((integrable_const _).add (integrable_sum_eval _ hD))
      (fun theta => (h1 k theta).trans_eq (by ring))).trans_eq ?_
    rw [integral_add (integrable_const _) (integrable_sum_eval _ hD), integral_sum_eval _ hD]
    simp [interactionMean]
  have h3 := (abs_integral_le_of_abs_le (integrable_poisson_affine (M.alpha * N) _ _) h2).trans_eq
    (integral_poisson_affine _ _ _)
  unfold pressure
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Nat.cast_zero, div_zero, abs_zero]
    positivity
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
    refine h3.trans_eq ?_
    push_cast
    ring

/-- The same, under `Admissible`. -/
theorem abs_pressure_le_of_admissible {p : ℕ} (M : Model p) (hM : Admissible M) (N : ℕ) :
    |pressure M N| ≤ Real.log 2 + fieldMean M + (M.alpha : ℝ) * interactionMean M :=
  abs_pressure_le M hM.interaction_integrable hM.field_integrable N

end ClosureD

#print axioms ClosureD.logMean_abs_le
#print axioms ClosureD.trialLog_abs_le
#print axioms ClosureD.abs_siteLog_le
#print axioms ClosureD.abs_log_edge_le
#print axioms ClosureD.abs_message_le
#print axioms ClosureD.hasSum_poisson_mean
#print axioms ClosureD.abs_functional_le
#print axioms ClosureD.phiSet_nonempty
#print axioms ClosureD.phi_isGLB
#print axioms ClosureD.phi_le_functional
#print axioms ClosureD.abs_phi_le
#print axioms ClosureD.variationalValue_isGLB
#print axioms ClosureD.variationalValue_le_phi
#print axioms ClosureD.abs_variationalValue_le
#print axioms ClosureD.abs_pressure_le
#print axioms ClosureD.abs_pressure_le_of_admissible
