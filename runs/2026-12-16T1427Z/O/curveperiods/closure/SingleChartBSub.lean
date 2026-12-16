import Mathlib
import Readings.CurveB
import ComparatorChallenges.CurvePeriodSubspace
import Closure.CurveChart

/-!
# Single-chart periods of reader B lie in the frozen `curvePeriodField` (copy of SingleChartB.lean against the CurvePeriodSubspace challenge, which redeclares the field; run 2026-12-16T1427Z)

If one chart (a choice of `n` of the reader's equations and a free coordinate, with the minor of
the Jacobian in the remaining coordinates nonvanishing along the whole path) contains the path,
then the reader-B iterated integral lies in the frozen field.

Chart data: `σ : Fin N ≃ Fin n ⊕ Unit` (the free coordinate is `σ.symm (Sum.inr ())`, the solved
ones are `σ.symm (Sum.inl j)`), `e : Fin m → ...` picks `n` equations.
-/

open MvPolynomial MeasureTheory

namespace TargetO.CurveSingleChartBSub

local notation "ℚ̄" => algebraicClosure ℚ ℂ

open TargetO.CurveChart

/-! ## Lifting polynomials with algebraic coefficients to `ℚ̄` -/

lemma exists_lift {ι : Type*} (p : MvPolynomial ι ℂ) (hp : ∀ m, IsAlgebraic ℚ (p.coeff m)) :
    ∃ q : MvPolynomial ι ℚ̄, map (algebraMap ℚ̄ ℂ) q = p := by
  have : p ∈ Set.range (MvPolynomial.map (algebraMap ℚ̄ ℂ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro z hz
    simp only [Finset.mem_coe, mem_coeffs_iff] at hz
    obtain ⟨m, -, rfl⟩ := hz
    exact ⟨⟨_, mem_algebraicClosure_iff.mpr (hp m)⟩, rfl⟩
  exact this

/-- A chosen `ℚ̄`-lift (junk `0` if the coefficients are not algebraic). -/
noncomputable def liftP {ι : Type*} (p : MvPolynomial ι ℂ) : MvPolynomial ι ℚ̄ := by
  classical
  exact if h : ∀ m, IsAlgebraic ℚ (p.coeff m) then Classical.choose (exists_lift p h) else 0

lemma map_liftP {ι : Type*} (p : MvPolynomial ι ℂ) (hp : ∀ m, IsAlgebraic ℚ (p.coeff m)) :
    map (algebraMap ℚ̄ ℂ) (liftP p) = p := by
  classical
  unfold liftP
  rw [dif_pos hp]
  exact Classical.choose_spec (exists_lift p hp)

lemma aeval_eq_eval_map {ι : Type*} (x : ι → ℂ) (p : MvPolynomial ι ℚ̄) :
    aeval x p = eval x (map (algebraMap ℚ̄ ℂ) p) := by
  rw [aeval_def, eval_map]

lemma aeval_mem {ι : Type*} (x : ι → ℂ) (hx : ∀ v, x v ∈ ℚ̄) (p : MvPolynomial ι ℚ̄) :
    aeval x p ∈ ℚ̄ := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact a.2
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

/-! ## Smoothness of polynomial evaluation -/

lemma contDiff_eval {ι : Type*} [Fintype ι] (q : MvPolynomial ι ℂ) :
    ContDiff ℝ 1 (fun x : ι → ℂ => eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : ι → ℂ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

/-! ## Subdivision lemmas -/

lemma differentiableAt_of_notMem {N : ℕ} (γ : ℝ → Fin N → ℂ) (P : Finset ℝ) (h0 : (0 : ℝ) ∈ P)
    (h1 : (1 : ℝ) ∈ P)
    (hP : ∀ a ∈ P, ∀ b ∈ P, a < b → (∀ c ∈ P, ¬ (a < c ∧ c < b)) → ContDiffOn ℝ 1 γ (Set.Icc a b))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (huP : u ∉ P) : DifferentiableAt ℝ γ u := by
  classical
  have hne1 : (P.filter (· < u)).Nonempty := ⟨0, by simp [h0, hu.1]⟩
  have hne2 : (P.filter (u < ·)).Nonempty := ⟨1, by simp [h1, hu.2]⟩
  have ha : (P.filter (· < u)).max' hne1 ∈ P ∧ (P.filter (· < u)).max' hne1 < u := by
    simpa using (P.filter (· < u)).max'_mem hne1
  have hb : (P.filter (u < ·)).min' hne2 ∈ P ∧ u < (P.filter (u < ·)).min' hne2 := by
    simpa using (P.filter (u < ·)).min'_mem hne2
  have hab := hP _ ha.1 _ hb.1 (ha.2.trans hb.2) (by
    rintro c hc ⟨hac, hcb⟩
    rcases lt_trichotomy c u with h | h | h
    · exact absurd (Finset.le_max' _ c (by simp [hc, h])) (not_le.mpr hac)
    · exact huP (h ▸ hc)
    · exact absurd (Finset.min'_le _ c (by simp [hc, h])) (not_le.mpr hcb))
  exact (hab.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ha.2 hb.2)

lemma sorted_pieces (P : Finset ℝ) (h0 : (0 : ℝ) ∈ P) (h1 : (1 : ℝ) ∈ P)
    (hP : ∀ c ∈ P, c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (k : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t k = 1 ∧ ∀ i, i < k → t i < t (i + 1) ∧ t i ∈ P ∧
      t (i + 1) ∈ P ∧ ∀ c ∈ P, ¬ (t i < c ∧ c < t (i + 1)) := by
  classical
  have hcard : 0 < P.card := Finset.card_pos.mpr ⟨0, h0⟩
  set e := P.orderEmbOfFin rfl
  refine ⟨P.card - 1, fun i => if h : i < P.card then e ⟨i, h⟩ else 1, ?_, ?_, ?_⟩
  · simp only [dif_pos hcard]
    rw [Finset.orderEmbOfFin_zero rfl hcard]
    exact le_antisymm (Finset.min'_le _ _ h0) (Finset.le_min' _ _ _ fun c hc => (hP c hc).1)
  · simp only [dif_pos (Nat.sub_lt hcard (Nat.succ_pos 0))]
    rw [Finset.orderEmbOfFin_last rfl hcard]
    exact le_antisymm (Finset.max'_le _ _ _ fun c hc => (hP c hc).2) (Finset.le_max' _ _ h1)
  · intro i hi
    have hi1 : i < P.card := by omega
    have hi2 : i + 1 < P.card := by omega
    simp only [dif_pos hi1, dif_pos hi2]
    refine ⟨e.strictMono (by simp [Fin.lt_def]), Finset.orderEmbOfFin_mem _ _ _,
      Finset.orderEmbOfFin_mem _ _ _, ?_⟩
    rintro c hc ⟨hlt1, hlt2⟩
    have : c ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hc
    obtain ⟨j, rfl⟩ := this
    have a1 := e.lt_iff_lt.mp hlt1
    have a2 := e.lt_iff_lt.mp hlt2
    simp only [Fin.lt_def] at a1 a2
    omega

/-! ## The chart -/

section Chart

variable {N n : ℕ} (σ : Fin N ≃ Fin n ⊕ Unit) (fl : Fin n → MvPolynomial (Fin N) ℚ̄)
  (γ : ℝ → Fin N → ℂ)

/-- The chart equations, as polynomials in the chart variables. -/
noncomputable def fK : Fin n → MvPolynomial (Fin n ⊕ Unit ⊕ Unit) ℚ̄ :=
  fun i => rename (emb n ∘ σ) (fl i)

/-- The minor, in the original coordinates. -/
noncomputable def M : MvPolynomial (Fin N) ℚ̄ :=
  (Matrix.of fun i j : Fin n => pderiv (σ.symm (Sum.inl j)) (fl i)).det

lemma embσ_injective : Function.Injective (emb n ∘ σ) :=
  (emb_injective n).comp σ.injective

lemma minor_eq : minor n (fK σ fl) = rename (emb n ∘ σ) (M σ fl) := by
  unfold minor M
  rw [AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, fK]
  have : (Sum.inl j : Fin n ⊕ Unit ⊕ Unit) = (emb n ∘ σ) (σ.symm (Sum.inl j)) := by
    simp [emb]
  rw [this, pderiv_rename (embσ_injective σ)]

lemma fK_vars (i : Fin n) : yv n ∉ (fK σ fl i).vars := by
  classical
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  rcases hσ : σ a with b | b <;> simp [hσ, emb, yv] at ha

/-- The value of the minor along the path. -/
noncomputable def D (s : ℝ) : ℂ := aeval (γ s) (M σ fl)

/-- The chart point over the path point at time `s`. -/
noncomputable def pointR (s : ℝ) : Fin n ⊕ Unit ⊕ Unit → ℂ :=
  Sum.elim (fun i => γ s (σ.symm (Sum.inl i)))
    (Sum.elim (fun _ => γ s (σ.symm (Sum.inr ()))) (fun _ => (D σ fl γ s)⁻¹))

lemma pointR_emb (s : ℝ) (w : Fin n ⊕ Unit) : pointR σ fl γ s (emb n w) = γ s (σ.symm w) := by
  rcases w with w | w <;> rfl

lemma pointR_comp (s : ℝ) : pointR σ fl γ s ∘ (emb n ∘ σ) = γ s := by
  funext j
  simp [pointR_emb]

lemma aeval_rename_point (s : ℝ) (q : MvPolynomial (Fin N) ℚ̄) :
    aeval (pointR σ fl γ s) (rename (emb n ∘ σ) q) = aeval (γ s) q := by
  rw [aeval_rename, pointR_comp]

variable (hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, aeval (γ s) (fl i) = 0)
  (hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, D σ fl γ s ≠ 0)

/-- Evaluation at the chart point (for `s ∈ [0,1]`). -/
noncomputable def homAt (s : Set.Icc (0 : ℝ) 1) : Chart n (fK σ fl) →ₐ[ℚ̄] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval (pointR σ fl γ s)) (by
    intro a ha
    have : chartIdeal n (fK σ fl) ≤ RingHom.ker (aeval (pointR σ fl γ s)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i | i, rfl⟩
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [rels, Sum.elim_inl, fK, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_rename_point]
        exact hzero s s.2 i
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [rels, Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
          aeval_X, map_one, minor_eq, aeval_rename_point]
        show (D σ fl γ s)⁻¹ * D σ fl γ s - 1 = 0
        rw [inv_mul_cancel₀ (hD s s.2), sub_self]
    exact RingHom.mem_ker.mp (this ha))

/-- The path in the chart, clamped to `[0,1]`. -/
noncomputable def c (s : ℝ) : Chart n (fK σ fl) →ₐ[ℚ̄] ℂ :=
  homAt σ fl γ hzero hD (Set.projIcc 0 1 zero_le_one s)

lemma c_mk {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (p : MvPolynomial (Fin n ⊕ Unit ⊕ Unit) ℚ̄) :
    c σ fl γ hzero hD s (Ideal.Quotient.mk _ p) = aeval (pointR σ fl γ s) p := by
  rw [c, Set.projIcc_of_mem _ hs]
  rfl

lemma D_eq (s : ℝ) : D σ fl γ s = eval (γ s) (map (algebraMap ℚ̄ ℂ) (M σ fl)) :=
  aeval_eq_eval_map _ _

include hD in
lemma pointR_contDiffOn {a b : ℝ} (hab : Set.Icc a b ⊆ Set.Icc 0 1)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    ContDiffOn ℝ 1 (pointR σ fl γ) (Set.Icc a b) := by
  refine contDiffOn_pi' ?_
  rintro (i | i | i)
  · exact contDiffOn_pi.mp hγ _
  · exact contDiffOn_pi.mp hγ _
  · show ContDiffOn ℝ 1 (fun s => (D σ fl γ s)⁻¹) _
    refine ContDiffOn.inv ?_ (fun s hs => hD s (hab hs))
    exact ((contDiff_eval _).comp_contDiffOn hγ).congr fun s _ => D_eq σ fl γ s

include hD in
lemma pointR_continuousOn (hγ : ContinuousOn γ (Set.Icc 0 1)) :
    ContinuousOn (pointR σ fl γ) (Set.Icc 0 1) := by
  refine continuousOn_pi.mpr ?_
  rintro (i | i | i)
  · exact continuousOn_pi.mp hγ _
  · exact continuousOn_pi.mp hγ _
  · show ContinuousOn (fun s => (D σ fl γ s)⁻¹) _
    refine ContinuousOn.inv₀ ?_ (fun s hs => hD s hs)
    exact ((contDiff_eval _).continuous.comp_continuousOn hγ).congr fun s _ => D_eq σ fl γ s

lemma c_contDiffOn {a b : ℝ} (hab : Set.Icc a b ⊆ Set.Icc 0 1)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) (g : Chart n (fK σ fl)) :
    ContDiffOn ℝ 1 (fun s => c σ fl γ hzero hD s g) (Set.Icc a b) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine ((contDiff_eval (map (algebraMap ℚ̄ ℂ) p)).comp_contDiffOn
    (pointR_contDiffOn σ fl γ hD hab hγ)).congr ?_
  intro s hs
  simp only [Function.comp_apply]
  rw [c_mk σ fl γ hzero hD (hab hs), aeval_eq_eval_map]

lemma c_continuousOn (hγ : ContinuousOn γ (Set.Icc 0 1)) (g : Chart n (fK σ fl)) :
    ContinuousOn (fun s => c σ fl γ hzero hD s g) (Set.Icc 0 1) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine ((contDiff_eval (map (algebraMap ℚ̄ ℂ) p)).continuous.comp_continuousOn
    (pointR_continuousOn σ fl γ hD hγ)).congr ?_
  intro s hs
  simp only [Function.comp_apply]
  rw [c_mk σ fl γ hzero hD hs, aeval_eq_eval_map]

lemma c_alg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hγs : ∀ j, IsAlgebraic ℚ (γ s j))
    (g : Chart n (fK σ fl)) : c σ fl γ hzero hD s g ∈ ℚ̄ := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [c_mk σ fl γ hzero hD hs]
  have hx : ∀ j, γ s j ∈ ℚ̄ := fun j => mem_algebraicClosure_iff.mpr (hγs j)
  apply aeval_mem
  rintro (i | i | i)
  · exact hx _
  · exact hx _
  · exact inv_mem (aeval_mem _ hx _)

/-- The frozen letter attached to B's form `ω = Σ ω_j dx_j`. -/
noncomputable def letter (ω : Fin N → MvPolynomial (Fin N) ℂ) :
    List (Chart n (fK σ fl) × Chart n (fK σ fl)) :=
  List.ofFn fun j => (Ideal.Quotient.mk _ (rename (emb n ∘ σ) (liftP (ω j))),
    Ideal.Quotient.mk _ (X (emb n (σ j))))

lemma integrand_eq (ω : Fin N → MvPolynomial (Fin N) ℂ) (hω : ReaderCurveB.IsAlgForm ω) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ γ u) :
    ReaderCurveB.formEval ω (γ u) (deriv γ u) =
      ((letter σ fl ω).map fun p => c σ fl γ hzero hD u p.1 *
        deriv (fun v => c σ fl γ hzero hD v p.2) u).sum := by
  rw [letter, List.map_ofFn, List.sum_ofFn, ReaderCurveB.formEval,
    deriv_pi (fun j => differentiableAt_pi.mp hd j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  congr 1
  · rw [c_mk σ fl γ hzero hD (Set.Ioo_subset_Icc_self hu), aeval_rename_point, aeval_eq_eval_map,
      map_liftP _ (hω j)]
  · symm
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    rw [c_mk σ fl γ hzero hD (Set.Ioo_subset_Icc_self hv), aeval_X, pointR_emb,
      Equiv.symm_apply_apply]

lemma iterInt_eq (P : Finset ℝ) (h1 : (1 : ℝ) ∈ P)
    (hdiff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∉ P → DifferentiableAt ℝ γ u)
    (ws : List (Fin N → MvPolynomial (Fin N) ℂ)) (hws : ∀ ω ∈ ws, ReaderCurveB.IsAlgForm ω) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ReaderCurveB.iterInt γ ws s =
      OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral
        (fun s => ⇑(c σ fl γ hzero hD s)) (ws.map (letter σ fl)) s := by
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ (P : Set ℝ) :=
    P.finite_toSet.countable.ae_notMem _
  induction ws with
  | nil =>
    intro s _
    simp [ReaderCurveB.iterInt, OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral]
  | cons ω ws ih =>
    intro s hs
    simp only [List.map_cons]
    rw [ReaderCurveB.iterInt, OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with u hu huI
    rw [Set.uIoc_of_le hs.1] at huI
    have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨huI.1, lt_of_le_of_ne (huI.2.trans hs.2) (fun h => hu (by rw [Finset.mem_coe, h]; exact h1))⟩
    rw [ih (fun ω' h => hws ω' (List.mem_cons_of_mem _ h)) u (Set.Ioo_subset_Icc_self hu01),
      mul_comm, integrand_eq σ fl γ hzero hD ω (hws ω List.mem_cons_self) hu01
        (hdiff u hu01 hu)]

end Chart

/-! ## The main theorem -/

theorem period_mem_of_chart {N m : ℕ} (f : Fin m → MvPolynomial (Fin N) ℂ)
    (hf : ReaderCurveB.IsSmoothAffineCurveEqs f)
    (γ : ℝ → Fin N → ℂ) (hγ : ReaderCurveB.IsPiecewiseC1Path (ReaderCurveB.zeroSet f) γ)
    (h0 : ∀ j, IsAlgebraic ℚ (γ 0 j)) (h1 : ∀ j, IsAlgebraic ℚ (γ 1 j))
    (ws : List (Fin N → MvPolynomial (Fin N) ℂ)) (hws : ∀ ω ∈ ws, ReaderCurveB.IsAlgForm ω)
    (hchart : ∃ (n : ℕ) (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (Matrix.of fun i j : Fin n =>
          MvPolynomial.eval (γ t) (MvPolynomial.pderiv (σ.symm (Sum.inl j)) (f (e i)))).det ≠ 0) :
    ReaderCurveB.iterInt γ ws 1 ∈
      OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField := by
  obtain ⟨n, σ, e, hmin⟩ := hchart
  obtain ⟨P, hP0, hP1, hPI, hPc⟩ := hγ.pieces
  set fl : Fin n → MvPolynomial (Fin N) ℚ̄ := fun i => liftP (f (e i)) with hfl_def
  have hfl : ∀ i, map (algebraMap ℚ̄ ℂ) (fl i) = f (e i) := fun i => map_liftP _ (hf.1 (e i))
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, aeval (γ s) (fl i) = 0 := by
    intro s hs i
    rw [aeval_eq_eval_map, hfl]
    exact hγ.mem s hs (e i)
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) 1, D σ fl γ s ≠ 0 := by
    intro s hs
    convert hmin s hs using 1
    rw [D_eq, M, RingHom.map_det, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← pderiv_map, hfl]
  have hy := fK_vars σ fl
  obtain ⟨k, t, ht0, htk, ht⟩ := sorted_pieces P hP0 hP1 hPI
  refine IntermediateField.subset_adjoin _ _
    ⟨Chart n (fK σ fl), inferInstance, inferInstance, chart_smooth hy, c σ fl γ hzero hD,
      ?_, c_continuousOn σ fl γ hzero hD hγ.cont, ⟨k, t, ht0, htk, ?_⟩,
      c_alg σ fl γ hzero hD ⟨le_rfl, zero_le_one⟩ h0,
      c_alg σ fl γ hzero hD ⟨zero_le_one, le_rfl⟩ h1, ws.map (letter σ fl), ?_⟩
  · funext P
    simpa using chart_rank hy P
  · intro i hi
    obtain ⟨hlt, hti, hti1, hnone⟩ := ht i hi
    refine ⟨hlt, fun g => c_contDiffOn σ fl γ hzero hD ?_ (hPc _ hti _ hti1 hlt hnone) g⟩
    exact Set.Icc_subset_Icc (hPI _ hti).1 (hPI _ hti1).2
  · exact iterInt_eq σ fl γ hzero hD P hP1
      (fun u hu huP => differentiableAt_of_notMem γ P hP0 hP1 hPc hu huP) ws hws 1
      ⟨zero_le_one, le_rfl⟩

end TargetO.CurveSingleChartBSub
