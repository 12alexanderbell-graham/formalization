import Readings.trihilbert
import ComparatorChallenges.TriangularHilbert
import Closure.TriHilbert
import Closure.TriHilbertRep
import Closure.TriHilbertPVDense
import Closure.TriHilbertPVLimit

/-! # Target O, family O90: the joint principal value, closed from the frozen `main_estimate` (run 2026-12-12T0228Z)

Steps (d), (e) of the plan in `runs/2026-12-12T0228Z/adjudication/O90.md` (Note 1), and the closures of
`ReaderA.reading_joint_principal_value`, `ReaderB.readingBilinearPV`, `ReaderC.reading_trihilbert_joint_pv`.

`Bpv F G z` is the limit of the truncations along `L = 𝓝[>] 0 ×ˢ atTop` (`limUnder`), which exists almost
everywhere by `Closure.TriHilbertPVLimit.ae_tendsto`. Then:
* every truncation is a.e. strongly measurable (`aesm_T`: measurable versions of `F, G`, the common null set of
  `Closure.TriHilbertRep.rep_core`, `StronglyMeasurable.integral_prod_right'`), so `Bpv` is
  (`aestronglyMeasurable_of_tendsto_ae`, the filter is countably generated);
* `|Bpv| ≤ S` a.e., `S` the frozen supremum (limit of values bounded by `S`), so the norm bound of each reader's
  maximal theorem (closed in `Closure.TriHilbert`) passes to `Bpv`, with that same constant;
* `|T_e − Bpv|^{3/2} ≤ (2 maximal)^{3/2}`, integrable by `main_estimate`, and `→ 0` a.e.: dominated convergence
  along the filter (`tendsto_lintegral_filter_of_dominated_convergence'`) gives the `L^{3/2}` convergence. -/

open OAI.TriangularHilbert MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open TargetO.TriHilbertPVLimit (L T)

namespace TargetO.TriHilbertPVJoint

/-! ## Measurability of the truncations -/

theorem sm_T {F G : Plane → ℂ} (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) (e : ℝ × ℝ) :
    StronglyMeasurable (T F G e) := by
  have h1 : Measurable (fun p : Plane × ℝ => F (p.1.1 + p.2, p.1.2)) := hF.measurable.comp (by fun_prop)
  have h2 : Measurable (fun p : Plane × ℝ => G (p.1.1, p.1.2 + p.2)) := hG.measurable.comp (by fun_prop)
  have h3 : Measurable (fun p : Plane × ℝ => ((p.2 : ℝ) : ℂ)) := Complex.measurable_ofReal.comp measurable_snd
  have hm : StronglyMeasurable
      (fun p : Plane × ℝ => F (p.1.1 + p.2, p.1.2) * G (p.1.1, p.1.2 + p.2) / ((p.2 : ℝ) : ℂ)) :=
    ((h1.mul h2).div h3).stronglyMeasurable
  exact hm.integral_prod_right' (ν := (volume : Measure ℝ).restrict (ReaderA.annulus e.1 e.2))

/-- Truncations of a.e.-equal inputs agree, for all `(ε, R)` at once, off one null set. -/
theorem T_ae_eq {F G F' G' : Plane → ℂ} (hF : F =ᵐ[volume] F') (hG : G =ᵐ[volume] G') :
    ∀ᵐ z, ∀ e : ℝ × ℝ, T F G e z = T F' G' e z := by
  filter_upwards [TargetO.TriHilbertRep.rep_core hF hG (fun a b t => a * b / (t : ℂ))] with z hz e
  exact hz _

theorem aesm_T {F G : Plane → ℂ} (hF : AEStronglyMeasurable F volume) (hG : AEStronglyMeasurable G volume)
    (e : ℝ × ℝ) : AEStronglyMeasurable (T F G e) volume :=
  (sm_T hF.stronglyMeasurable_mk hG.stronglyMeasurable_mk e).aestronglyMeasurable.congr
    ((T_ae_eq hF.ae_eq_mk hG.ae_eq_mk).mono fun _ hz => (hz e).symm)

/-! ## The principal value -/

/-- The joint principal value `B(F,G)(z) = lim_{ε ↓ 0, R ↑ ∞} B_{ε,R}(F,G)(z)` (`limUnder`; it is the genuine
limit almost everywhere, `pv_tendsto`). -/
noncomputable def Bpv (F G : Plane → ℂ) (z : Plane) : ℂ := limUnder L (fun e => T F G e z)

theorem pv_tendsto (hM : MainEstimate) {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    ∀ᵐ z, Tendsto (fun e => T F G e z) L (𝓝 (Bpv F G z)) := by
  filter_upwards [TargetO.TriHilbertPVLimit.ae_tendsto hM hF hG] with z hz
  exact tendsto_nhds_limUnder hz

theorem aesm_Bpv (hM : MainEstimate) {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    AEStronglyMeasurable (Bpv F G) volume :=
  aestronglyMeasurable_of_tendsto_ae L (fun e => aesm_T hF.aestronglyMeasurable hG.aestronglyMeasurable e)
    (pv_tendsto hM hF hG)

/-- `|B(F,G)| ≤ S(F,G)` almost everywhere (`S` the frozen supremum over `Endpoints`). -/
theorem Bpv_le_S (hM : MainEstimate) {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume) :
    ∀ᵐ z, ‖Bpv F G z‖ₑ ≤ TargetO.TriHilbert.S F G z := by
  filter_upwards [pv_tendsto hM hF hG] with z hz
  exact le_of_tendsto ((continuous_enorm.tendsto _).comp hz)
    (TargetO.TriHilbertPVLimit.eventually_good.mono fun e he => TargetO.TriHilbertPVLimit.enorm_T_le he z)

theorem rpow_ne_top_of {x : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (h : x ^ a ≠ ⊤) : x ≠ ⊤ := by
  rintro rfl
  exact h (ENNReal.top_rpow_of_pos ha)

/-- **`L^{3/2}` convergence** of the truncations to `B(F,G)`, for any exponent `p` with `p.toReal = 3/2`. -/
theorem pv_Lp (hM : MainEstimate) {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume)
    {p : ℝ≥0∞} (hp : p.toReal = 3 / 2) :
    Tendsto (fun e => eLpNorm (fun z => T F G e z - Bpv F G z) p volume) L (𝓝 0) := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have hpt : p ≠ ⊤ := by intro h; rw [h] at hp; norm_num at hp
  obtain ⟨C, hC⟩ := hM
  have hM' : MainEstimate := ⟨C, hC⟩
  obtain ⟨hgood, hmm, hmb⟩ := hC F G hF hG
  have hB := aesm_Bpv hM' hF hG
  have hlim := pv_tendsto hM' hF hG
  have hBS := Bpv_le_S hM' hF hG
  -- the integral of the bound is finite
  set I := ∫⁻ z, maximal F G z ^ ((3 : ℝ) / 2)
  have hI : I ≠ ⊤ := by
    refine rpow_ne_top_of (a := (2 : ℝ) / 3) (by norm_num) ?_
    refine ne_top_of_le_ne_top ?_ hmb
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.eLpNorm_lt_top.ne)
      hG.eLpNorm_lt_top.ne
  have hfin : ∫⁻ z, (2 * maximal F G z) ^ ((3 : ℝ) / 2) ≠ ⊤ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top) hI
  have hint : Tendsto (fun e => ∫⁻ z, ‖T F G e z - Bpv F G z‖ₑ ^ ((3 : ℝ) / 2)) L (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := volume) (l := L)
      (F := fun e z => ‖T F G e z - Bpv F G z‖ₑ ^ ((3 : ℝ) / 2)) (f := fun _ => 0)
      (fun z => (2 * maximal F G z) ^ ((3 : ℝ) / 2))
      (Eventually.of_forall fun e =>
        ((aesm_T hF.aestronglyMeasurable hG.aestronglyMeasurable e).sub hB).enorm.pow_const _) ?_ hfin ?_
    · simpa using this
    · filter_upwards [TargetO.TriHilbertPVLimit.eventually_good] with e he
      filter_upwards [hgood, hBS] with z hz hbz
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [TargetO.TriHilbert.maximal_eq hz, two_mul]
      exact (enorm_sub_le).trans (add_le_add (TargetO.TriHilbertPVLimit.enorm_T_le he z) hbz)
    · filter_upwards [hlim] with z hz
      have h1 : Tendsto (fun e => T F G e z - Bpv F G z) L (𝓝 0) := by
        simpa using hz.sub_const (Bpv F G z)
      have h2 := ((continuous_enorm.tendsto (0 : ℂ)).comp h1)
      have h3 := ((ENNReal.continuous_rpow_const (y := (3 : ℝ) / 2)).tendsto _).comp h2
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using h3
  have h4 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ) / 3)).tendsto _).comp hint
  rw [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h4
  refine h4.congr fun e => ?_
  have hm : AEStronglyMeasurable (fun z => T F G e z - Bpv F G z) volume :=
    (aesm_T hF.aestronglyMeasurable hG.aestronglyMeasurable e).sub hB
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hm, hp]
  norm_num

/-- Norm bound: `‖B(F,G)‖_p ≤ ‖g‖_p` for any `g ≥ S(F,G)` a.e. -/
theorem Bpv_eLpNorm_le (hM : MainEstimate) {F G : Plane → ℂ} (hF : MemLp F 3 volume) (hG : MemLp G 3 volume)
    {g : Plane → ℝ≥0∞} (hg : ∀ᵐ z, TargetO.TriHilbert.S F G z ≤ g z) (p : ℝ≥0∞) :
    eLpNorm (Bpv F G) p volume ≤ eLpNorm g p volume := by
  refine eLpNorm_mono_enorm_ae (aesm_Bpv hM hF hG) ?_
  filter_upwards [Bpv_le_S hM hF hG, hg] with z h1 h2
  rw [enorm_eq_self]
  exact h1.trans h2

/-! ## Closures -/

theorem closure_A_pv (hF : type_of% @main_estimate) : type_of% @ReaderA.reading_joint_principal_value := by
  obtain ⟨-, C, hC⟩ := TargetO.TriHilbert.closure_A hF
  have hgood : ∀ F G : Plane → ℂ, MemLp F 3 volume → MemLp G 3 volume → ∀ᵐ z, GoodPoint F G z :=
    fun F G a b => (hF.choose_spec F G a b).1
  refine ⟨C, fun F G hF' hG' => ?_⟩
  have hb : eLpNorm (Bpv F G) (3 / 2) volume ≤ (C : ℝ≥0∞) * eLpNorm F 3 volume * eLpNorm G 3 volume := by
    refine (Bpv_eLpNorm_le hF hF' hG' (g := ReaderA.Bstar F G) ?_ (3 / 2)).trans (hC F G hF' hG')
    filter_upwards [hgood F G hF' hG'] with z hz
    rw [TargetO.TriHilbert.bstarA hz]
  have hmem : MemLp (Bpv F G) (3 / 2) volume := by
    have hlt : eLpNorm (Bpv F G) (3 / 2) volume < ⊤ := hb.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hF'.eLpNorm_lt_top) hG'.eLpNorm_lt_top)
    -- `MemLp` is `AEStronglyMeasurable ∧ eLpNorm < ⊤` in older Mathlib, `eLpNorm < ⊤` in newer
    first
      | exact ⟨aesm_Bpv hF hF' hG', hlt⟩
      | exact hlt
  exact ⟨hC F G hF' hG', Bpv F G, hmem, pv_tendsto hF hF' hG',
    pv_Lp hF hF' hG' (by rw [ENNReal.toReal_div]; norm_num), hb⟩

theorem closure_B_pv (hF : type_of% @main_estimate) : type_of% @ReaderB.readingBilinearPV := by
  intro C hC F G hF' hG'
  refine ⟨Bpv F G, pv_tendsto hF hF' hG', pv_Lp hF hF' hG'
    (by unfold ReaderB.p32; rw [ENNReal.toReal_ofReal (by norm_num)]), ?_⟩
  refine (Bpv_eLpNorm_le hF hF' hG' (g := ReaderB.Bstar F G) ?_ _).trans (hC F G hF' hG')
  exact Eventually.of_forall fun z => by rw [TargetO.TriHilbert.bstarB]

theorem closure_C_pv (hF : type_of% @main_estimate) : type_of% @ReaderC.reading_trihilbert_joint_pv := by
  obtain ⟨C, hC⟩ := TargetO.TriHilbert.closure_C hF
  refine ⟨C, fun F G hF' hG' => ⟨Bpv F G, ?_, ?_, ?_⟩⟩
  · filter_upwards [pv_tendsto hF hF' hG'] with z hz
    simp only [TargetO.TriHilbertPVDense.readerC_B_eq]
    exact hz
  · simp only [TargetO.TriHilbertPVDense.readerC_B_eq]
    exact pv_Lp hF hF' hG' (p := (3 / 2 : ℝ≥0∞)) (by rw [ENNReal.toReal_div]; norm_num)
  · refine le_trans ?_ (hC F G hF' hG')
    unfold ReaderC.lpNorm32
    gcongr ?_ ^ _
    refine lintegral_mono_ae ?_
    filter_upwards [Bpv_le_S hF hF' hG'] with z hz
    rw [TargetO.TriHilbert.bstarC, ofReal_norm_eq_enorm]
    exact ENNReal.rpow_le_rpow hz (by norm_num)

end TargetO.TriHilbertPVJoint

#print axioms TargetO.TriHilbertPVJoint.closure_A_pv
#print axioms TargetO.TriHilbertPVJoint.closure_B_pv
#print axioms TargetO.TriHilbertPVJoint.closure_C_pv
