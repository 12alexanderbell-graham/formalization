import Readings.trihilbert
import ComparatorChallenges.TriangularHilbert
import Closure.TriHilbert
import Closure.TriHilbertBound
import Closure.TriHilbertScalar
import Closure.TriHilbertPVLimit
import Closure.TriHilbertPVJoint

/-! # Target O, family O90: the joint scalar principal value, closed from the frozen `main_estimate`
(run 2026-12-12T0228Z)

Closes `ReaderA.reading_scalar_principal_value` and `ReaderC.reading_trihilbert_scalar_pv` (Note 2 of
`runs/2026-12-12T0228Z/adjudication/O90.md`).

With `F = F0 G₀`, `G = F1 G₁`, `H = F2 G₂` (`Closure.TriHilbertScalar`: the determinant-one change of variables `Ψ`),
`Λ_{ε,R}(G₀,G₁,G₂) = ∫ H · B_{ε,R}(F,G)` for `0 < ε < R` (`lam_eq`, extracted from `Closure.TriHilbertScalar.core`:
Tonelli + the elementary bound for integrability, then Fubini). The limit is `∫ H · B(F,G)` with `B = Bpv` the
joint principal value of `Closure.TriHilbertPVJoint`, and by Hölder (`3`, `3/2`)
`|Λ_{ε,R} − ∫ H·B| ≤ ‖H‖₃ ‖B_{ε,R}(F,G) − B(F,G)‖_{3/2} → 0` (`Closure.TriHilbertPVJoint.pv_Lp`). -/

open OAI.TriangularHilbert MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open TargetO.TriHilbertPVLimit (L T)
open TargetO.TriHilbertScalar (F0 F1 F2 K Psi)

namespace TargetO.TriHilbertPVScalar

/-- The Fubini identity `Λ_{ε,R}(G₀,G₁,G₂) = ∫ H · B_{ε,R}(F,G)` (from `Closure.TriHilbertScalar.core`). -/
theorem lam_eq {G₀ G₁ G₂ : ℝ × ℝ → ℂ} (h₀ : MemLp G₀ 3 volume) (h₁ : MemLp G₁ 3 volume)
    (h₂ : MemLp G₂ 3 volume) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) :
    ReaderA.Lambda ε R G₀ G₁ G₂ = ∫ z, F2 G₂ z * T (F0 G₀) (F1 G₁) (ε, R) z := by
  set A := ReaderA.annulus ε R
  set F := F0 G₀
  set G := F1 G₁
  set H := F2 G₂
  have hF : MemLp F 3 volume := h₀.comp_measurePreserving TargetO.TriHilbertScalar.mp_L
  have hG : MemLp G 3 volume := h₁.comp_measurePreserving TargetO.TriHilbertScalar.mp_L'
  have hH : MemLp H 3 volume := h₂.comp_measurePreserving TargetO.TriHilbertScalar.mp_N
  have hLam : ReaderA.Lambda ε R G₀ G₁ G₂ =
      ∫ p, K F G H p ∂((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A)) := by
    unfold ReaderA.Lambda
    rw [← TargetO.TriHilbertScalar.mp_Psie.setIntegral_preimage_emb Psi.measurableEmbedding,
      TargetO.TriHilbertScalar.pre_Psi, TargetO.TriHilbertScalar.vol_restrict]
    exact integral_congr_ae (ae_of_all _ fun p => TargetO.TriHilbertScalar.tri_Psi G₀ G₁ G₂ p)
  have hKm : AEStronglyMeasurable (K F G H)
      ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A)) := by
    have := (TargetO.TriHilbertScalar.aesm_K hF.aestronglyMeasurable hG.aestronglyMeasurable
      hH.aestronglyMeasurable).restrict (s := univ ×ˢ A)
    rwa [← Measure.volume_eq_prod, TargetO.TriHilbertScalar.vol_restrict] at this
  have slice_abs : ∀ z : ℝ × ℝ, ∫⁻ t, ‖K F G H (z, t)‖ₑ ∂((volume : Measure ℝ).restrict A) ≤
      ‖H z‖ₑ * TargetO.TriHilbertBound.Phi F G A z := by
    intro z
    unfold TargetO.TriHilbertBound.Phi K
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    refine lintegral_mono fun t => ?_
    show ‖H z * (F (z.1 + t, z.2) * G (z.1, z.2 + t) / (t : ℂ))‖ₑ ≤ _
    rw [enorm_mul]
    gcongr
    by_cases ht : t = 0
    · simp [ht]
    · rw [div_eq_mul_inv, enorm_mul, enorm_mul, enorm_inv (Complex.ofReal_ne_zero.2 ht),
        TargetO.TriHilbertScalar.enorm_ofReal]
  obtain ⟨hPm, hPb⟩ := TargetO.TriHilbertBound.main_bound hF hG hε hR
  have hHm : AEMeasurable (fun z => ‖H z‖ₑ) volume := hH.aestronglyMeasurable.enorm
  have fin : ∫⁻ z, ‖H z‖ₑ * TargetO.TriHilbertBound.Phi F G A z < ⊤ := by
    refine (TargetO.TriHilbertScalar.holder hHm hPm).trans_lt ?_
    rw [TargetO.TriHilbertScalar.eLpNorm3 hH.aestronglyMeasurable]
    refine ENNReal.mul_lt_top hH.eLpNorm_lt_top (hPb.trans_lt ?_)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      hF.eLpNorm_lt_top) hG.eLpNorm_lt_top
  have hK : Integrable (K F G H) ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict A)) := by
    refine ⟨hKm, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hKm.enorm]
    exact (lintegral_mono slice_abs).trans_lt fin
  have hslice : ∀ z : ℝ × ℝ, ∫ t, K F G H (z, t) ∂((volume : Measure ℝ).restrict A) =
      H z * T F G (ε, R) z := by
    intro z
    show ∫ t in A, H z * (F (z.1 + t, z.2) * G (z.1, z.2 + t) / (t : ℂ)) = H z * T F G (ε, R) z
    rw [integral_const_mul]
    rfl
  rw [hLam, integral_prod _ hK]
  simp_rw [hslice]

/-- **Joint scalar principal value**: `Λ_{ε,R}(G₀,G₁,G₂) → ∫ H · B(F,G)` along `𝓝[>] 0 ×ˢ atTop`. -/
theorem spv (hM : MainEstimate) {G₀ G₁ G₂ : ℝ × ℝ → ℂ} (h₀ : MemLp G₀ 3 volume) (h₁ : MemLp G₁ 3 volume)
    (h₂ : MemLp G₂ 3 volume) :
    Tendsto (fun e : ℝ × ℝ => ReaderA.Lambda e.1 e.2 G₀ G₁ G₂) L
      (𝓝 (∫ z, F2 G₂ z * TargetO.TriHilbertPVJoint.Bpv (F0 G₀) (F1 G₁) z)) := by
  set F := F0 G₀
  set G := F1 G₁
  set H := F2 G₂
  have hF : MemLp F 3 volume := h₀.comp_measurePreserving TargetO.TriHilbertScalar.mp_L
  have hG : MemLp G 3 volume := h₁.comp_measurePreserving TargetO.TriHilbertScalar.mp_L'
  have hH : MemLp H 3 volume := h₂.comp_measurePreserving TargetO.TriHilbertScalar.mp_N
  obtain ⟨C, hC⟩ := hM
  have hM' : MainEstimate := ⟨C, hC⟩
  obtain ⟨hgood, -, hmb⟩ := hC F G hF hG
  have hI : ∫⁻ z, maximal F G z ^ ((3 : ℝ) / 2) ≠ ⊤ := by
    refine TargetO.TriHilbertPVJoint.rpow_ne_top_of (a := (2 : ℝ) / 3) (by norm_num) ?_
    refine ne_top_of_le_ne_top ?_ hmb
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hF.eLpNorm_lt_top.ne)
      hG.eLpNorm_lt_top.ne
  have hol : ∀ X : ℝ × ℝ → ℂ, AEStronglyMeasurable X volume →
      ∫⁻ z, ‖H z * X z‖ₑ ≤ eLpNorm H 3 volume * (∫⁻ z, ‖X z‖ₑ ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
    intro X hX
    simp_rw [enorm_mul]
    rw [← TargetO.TriHilbertScalar.eLpNorm3 hH.aestronglyMeasurable]
    exact TargetO.TriHilbertScalar.holder hH.aestronglyMeasurable.enorm hX.enorm
  have hintX : ∀ X : ℝ × ℝ → ℂ, AEStronglyMeasurable X volume → (∀ᵐ z, ‖X z‖ₑ ≤ maximal F G z) →
      Integrable (fun z => H z * X z) volume := by
    intro X hX hXm
    refine ⟨hH.aestronglyMeasurable.mul hX, ?_⟩
    unfold HasFiniteIntegral
    refine (hol X hX).trans_lt (ENNReal.mul_lt_top hH.eLpNorm_lt_top ?_)
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top hI (lintegral_mono_ae ?_))
    filter_upwards [hXm] with z hz
    exact ENNReal.rpow_le_rpow hz (by norm_num)
  have hBm := TargetO.TriHilbertPVJoint.aesm_Bpv hM' hF hG
  have hBi : Integrable (fun z => H z * TargetO.TriHilbertPVJoint.Bpv F G z) volume := by
    refine hintX _ hBm ?_
    filter_upwards [TargetO.TriHilbertPVJoint.Bpv_le_S hM' hF hG, hgood] with z hz hg
    rw [TargetO.TriHilbert.maximal_eq hg]
    exact hz
  have hu := TargetO.TriHilbertPVJoint.pv_Lp hM' hF hG (p := (3 / 2 : ℝ≥0∞))
    (by rw [ENNReal.toReal_div]; norm_num)
  have hlim : Tendsto (fun e => eLpNorm H 3 volume *
      eLpNorm (fun z => T F G e z - TargetO.TriHilbertPVJoint.Bpv F G z) (3 / 2) volume) L (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hu (Or.inr hH.eLpNorm_lt_top.ne)
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [TargetO.TriHilbertPVLimit.eventually_good] with e he
  have hTm := TargetO.TriHilbertPVJoint.aesm_T hF.aestronglyMeasurable hG.aestronglyMeasurable e
  have hTi : Integrable (fun z => H z * T F G e z) volume := by
    refine hintX _ hTm ?_
    filter_upwards [hgood] with z hg
    rw [TargetO.TriHilbert.maximal_eq hg]
    exact TargetO.TriHilbertPVLimit.enorm_T_le he z
  have hlam : ReaderA.Lambda e.1 e.2 G₀ G₁ G₂ = ∫ z, H z * T F G e z := lam_eq h₀ h₁ h₂ he.1 he.2
  rw [hlam, edist_dist, dist_eq_norm, ofReal_norm_eq_enorm, ← integral_sub hTi hBi]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hfun : ∀ z, ‖H z * T F G e z - H z * TargetO.TriHilbertPVJoint.Bpv F G z‖ₑ =
      ‖H z * (T F G e z - TargetO.TriHilbertPVJoint.Bpv F G z)‖ₑ := fun z => by rw [mul_sub]
  rw [lintegral_congr hfun]
  have hdm : AEStronglyMeasurable (fun z => T F G e z - TargetO.TriHilbertPVJoint.Bpv F G z) volume :=
    hTm.sub hBm
  refine (hol _ hdm).trans (le_of_eq ?_)
  have hp : ((3 : ℝ≥0∞) / 2).toReal = 3 / 2 := by rw [ENNReal.toReal_div]; norm_num
  have hp0 : (3 : ℝ≥0∞) / 2 ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have hpt : (3 : ℝ≥0∞) / 2 ≠ ⊤ := by intro h; rw [h] at hp; norm_num at hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hdm, hp]
  norm_num

/-! ## Closures -/

theorem closure_A_spv (hF : type_of% @main_estimate) : type_of% @ReaderA.reading_scalar_principal_value := by
  intro G₀ G₁ G₂ h₀ h₁ h₂
  exact ⟨_, spv hF h₀ h₁ h₂⟩

theorem closure_C_spv (hF : type_of% @main_estimate) : type_of% @ReaderC.reading_trihilbert_scalar_pv := by
  intro G₀ G₁ G₂ h₀ h₁ h₂
  have e : ∀ ε R : ℝ, ReaderC.Lam ε R G₀ G₁ G₂ = ReaderA.Lambda ε R G₀ G₁ G₂ := by
    intro ε R
    unfold ReaderC.Lam ReaderA.Lambda
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    unfold ReaderA.triIntegrand
    push_cast
    rw [div_eq_mul_inv]
  simp only [e]
  exact ⟨_, spv hF h₀ h₁ h₂⟩

end TargetO.TriHilbertPVScalar

#print axioms TargetO.TriHilbertPVScalar.closure_A_spv
#print axioms TargetO.TriHilbertPVScalar.closure_C_spv
