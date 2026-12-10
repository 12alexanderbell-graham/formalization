import Readings.vlasov
import Closure.VlasovTransportLib

/-!
# Reader C's local uniqueness for family `vlasov` (target O, run 2026-12-10T0428Z)

Proves the last named Prop of reader C, `VlasovClosure.LocalUniquenessC` (uniqueness among
reader-C classical solutions on `[0, T₁)` and `[0, T₂)`), from OpenAI's library theorem
`OAI.RVM.classical_unique_before` (`LocalPDE/FiniteUniqueness.lean`), and closes reader C's
whole theorem: `VlasovClosure.closure_C_thm_global_lib : type_of% @ReaderC.reading_thm_global`.

The library's `ClassicalBefore d s τ` needs only `C¹` on the half-space `{t ≥ 0}`, `f ≥ 0`,
`TimeContinuousL2`, `CompactOnFiniteHorizons`, the equations for `t < τ` and the data; no `C^∞`.
A reader-C solution on `[0, T)` is defined only up to `T`, so it is cut off in time at
`τ < H < T` with the library's smooth cutoff (`cutoffPrefix τ H`, `Geometry/UpperTimeCut.lean`)
after the coordinate change `solT` (`Fin 3 → ℝ` ↔ `EuclideanSpace ℝ (Fin 3)`). The library's own
cutoff lemma `cutoff_classical_before` assumes `C^∞` (`SmoothClassicalPrefix`), because
`contDiffOn_upperTimeExtend` is stated for `∞` only; `contDiffOn_upperTimeExtend_one` below is its
`C¹` copy (same proof). The `L²` curve on `[0, H]` is built from reader C's `∫ ‖E t − E t₀‖² → 0`
by clamping time at `H` (`tcl2_prefix`). The equations for `t < τ` are transported with the
Transport lemmas (`vlasovC_eq`, `dtC_eq`, `curlC_eq`, `divC_eq`, `curC_eq`, `rhoA_eq`), after
replacing reader C's derivatives within `[0, T)` by derivatives within `[0, ∞)` of the cut-off
solution, which agrees with reader C's near every time `< τ` (`fdw_local`).

Imports the library (through `Closure.VlasovTransportLib`, the library-environment copy of
`Closure.VlasovTransport`), never the comparator challenge.
-/

open scoped ContDiff Topology
open MeasureTheory Filter Set
open OAI.RVM

namespace VlasovTransport

open VlasovClosure

section GenericUniq

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `C¹` copy of the library's `contDiffOn_upperTimeExtend` (stated there for `C^∞` only). -/
theorem contDiffOn_upperTimeExtend_one {τ H : ℝ} (hτ : τ < H) {F : ℝ × X → W}
    (hF : ContDiffOn ℝ 1 F {p | p.1 ∈ Icc 0 H}) :
    ContDiffOn ℝ 1 (upperTimeExtend τ H F) {p | 0 ≤ p.1} := by
  have hcut : ContDiff ℝ 1 (upperTimeCut τ H) := (contDiff_upperTimeCut τ H).of_le (by decide)
  intro p hp
  by_cases hpt : p.1 < H
  · have hlocal : {q : ℝ × X | q.1 ∈ Icc 0 H} ∈ 𝓝[{q | 0 ≤ q.1}] p := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hpt),
        self_mem_nhdsWithin] with q hq hq0
      exact ⟨hq0, hq.le⟩
    exact ((hcut.comp contDiff_fst).contDiffAt.contDiffWithinAt).smul
      ((hF p ⟨hp, hpt.le⟩).mono_of_mem_nhdsWithin hlocal)
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (upperTimeExtend_eventually_zero hτ F (show (τ + H) / 2 < p.1 by linarith))).contDiffWithinAt

/-- Derivatives within two sets of two functions agree at `p` if the functions and the sets
agree on the open set `{q.1 < τ}` containing `p`. -/
theorem fdw_local {g₁ g₂ : ℝ × X → W} {S₁ S₂ : Set (ℝ × X)} {p : ℝ × X} {τ : ℝ} (hp : p.1 < τ)
    (hg : ∀ q : ℝ × X, q.1 < τ → g₁ q = g₂ q) (hS : ∀ q : ℝ × X, q.1 < τ → (q ∈ S₁ ↔ q ∈ S₂)) :
    fderivWithin ℝ g₁ S₁ p = fderivWithin ℝ g₂ S₂ p := by
  have hn : {q : ℝ × X | q.1 < τ} ∈ 𝓝 p := (isOpen_lt continuous_fst continuous_const).mem_nhds hp
  have h1 : S₁ =ᶠ[𝓝 p] S₂ := by
    filter_upwards [hn] with q hq
    exact propext (hS q hq)
  have h2 : g₁ =ᶠ[𝓝 p] g₂ := by
    filter_upwards [hn] with q hq
    exact hg q hq
  rw [fderivWithin_congr_set h1]
  exact h2.fderivWithin_eq_of_nhds

end GenericUniq

/-- Reader C's `L²` continuity (`∫ ‖G t − G t₀‖² → 0`) as `eLpNorm → 0`. -/
theorem eLp_tendsto_of_int {G : ℝ × V3 → V3} {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hL : ∀ t ∈ I, MemLp (fun x => G (t, x)) 2 volume)
    (hc : Tendsto (fun t => ∫ x, ‖G (t, x) - G (t₀, x)‖ ^ 2) (𝓝[I] t₀) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => G (t, x) - G (t₀, x)) 2 volume) (𝓝[I] t₀) (𝓝 0) := by
  have hm : ∀ᶠ t in 𝓝[I] t₀, MemLp (fun x => G (t, x) - G (t₀, x)) 2 volume := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hL t ht).sub (hL t₀ ht₀)
  have h1 : Tendsto (fun t => (eLpNorm (fun x => G (t, x) - G (t₀, x)) 2 volume).toReal ^ 2)
      (𝓝[I] t₀) (𝓝 0) := by
    refine hc.congr' ?_
    filter_upwards [hm] with t ht
    exact integral_sq_eq ht
  have h2 : Tendsto (fun t => (eLpNorm (fun x => G (t, x) - G (t₀, x)) 2 volume).toReal)
      (𝓝[I] t₀) (𝓝 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq ENNReal.toReal_nonneg
  have h4 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h4
  refine h4.congr' ?_
  filter_upwards [hm] with t ht
  exact ENNReal.ofReal_toReal ht.eLpNorm_ne_top

/-- The `L²` curve on `[0, H]` of a reader-C field on `[0, T)`, `H < T`, in frozen coordinates
(time clamped at `H`, then `tcl2_of`). -/
theorem tcl2_prefix {G : ℝ × V3 → V3} {T H : ℝ} (hH : 0 ≤ H) (hHT : H < T)
    (hL : ∀ t ∈ Ico 0 T, MemLp (fun x => G (t, x)) 2 volume)
    (hc : ∀ t₀ ∈ Ico 0 T,
      Tendsto (fun t => ∫ x, ‖G (t, x) - G (t₀, x)‖ ^ 2) (𝓝[Ico 0 T] t₀) (𝓝 0)) :
    ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 H) ∧
      ∀ t ∈ Icc 0 H, (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => eL (G (t, eL.symm x))) := by
  have hm : ∀ t : ℝ, 0 ≤ t → min t H ∈ Ico 0 T :=
    fun t ht => ⟨le_min ht hH, (min_le_right _ _).trans_lt hHT⟩
  have hK : TimeContinuousL2 (fun p : ℝ × Vec => eL (G (min p.1 H, eL.symm p.2))) := by
    refine tcl2_of (fun t ht => ?_) (fun t₀ ht₀ => ?_)
    · exact (eL : V3 →L[ℝ] Vec).comp_memLp' ((hL _ (hm t ht)).comp_measurePreserving mp_eLs)
    · have hmin : Tendsto (fun t : ℝ => min t H) (𝓝[Ici 0] t₀) (𝓝[Ico 0 T] (min t₀ H)) :=
        tendsto_nhdsWithin_iff.2
          ⟨((continuous_id.min continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun t ht => hm t ht⟩
      have h0 := (eLp_tendsto_of_int (hm t₀ ht₀) hL (hc _ (hm t₀ ht₀))).comp hmin
      have hD : ∀ᶠ t in 𝓝[Ici 0] t₀,
          AEStronglyMeasurable (fun x => G (min t H, x) - G (min t₀ H, x)) volume := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ((hL _ (hm t ht)).sub (hL _ (hm t₀ ht₀))).aestronglyMeasurable
      have h5 := tendsto_transport mp_eLs (eL : V3 →L[ℝ] Vec)
        (D := fun t x => G (min t H, x) - G (min t₀ H, x)) hD h0
      refine h5.congr fun t => ?_
      first
      | rfl
      | (congr 1; funext x; simp [map_sub]; done)
  obtain ⟨F₂, hF₂c, hF₂e⟩ := hK
  refine ⟨F₂, hF₂c.mono Icc_subset_Ici_self, fun t ht => ?_⟩
  have h6 := hF₂e t ht.1
  simpa only [min_eq_left ht.2] using h6

/-- A reader-C classical solution on `[0, T)`, transported to frozen coordinates and cut off in
time after `τ` (`τ < H < T`), is a library `ClassicalBefore` solution with horizon `τ`. -/
theorem classicalBefore_of_C {f0 : V3 → V3 → ℝ} {E0 B0 : V3 → V3} {T τ H : ℝ}
    {f : ℝ × V3 × V3 → ℝ} {E B : ℝ × V3 → V3}
    (h : ReaderC.IsClassical (Ico 0 T) f0 E0 B0 f E B) (hτ : 0 ≤ τ) (hτH : τ < H) (hHT : H < T) :
    ClassicalBefore (datumT (fun p => f0 p.1 p.2) E0 B0) (cutoffPrefix τ H (solT f E B)) τ := by
  have hH : 0 ≤ H := hτ.trans hτH.le
  have hT0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, by linarith⟩
  -- `C¹` on `{t ≥ 0}`
  have hfΦ : ContDiffOn ℝ 1 (solT f E B).f {p : ℝ × Phase | p.1 ∈ Icc 0 H} :=
    h.f_cd.comp Φb.contDiff.contDiffOn
      (fun p hp => (⟨hp.1, hp.2.trans_lt hHT⟩ : p.1 ∈ Ico 0 T))
  have hEΨ : ContDiffOn ℝ 1 (solT f E B).E {p : ℝ × Vec | p.1 ∈ Icc 0 H} :=
    (eL : V3 →L[ℝ] Vec).contDiff.comp_contDiffOn (h.E_cd.comp Ψb.contDiff.contDiffOn
      (fun p hp => (⟨hp.1, hp.2.trans_lt hHT⟩ : p.1 ∈ Ico 0 T)))
  have hBΨ : ContDiffOn ℝ 1 (solT f E B).B {p : ℝ × Vec | p.1 ∈ Icc 0 H} :=
    (eL : V3 →L[ℝ] Vec).contDiff.comp_contDiffOn (h.B_cd.comp Ψb.contDiff.contDiffOn
      (fun p hp => (⟨hp.1, hp.2.trans_lt hHT⟩ : p.1 ∈ Ico 0 T)))
  generalize hs : cutoffPrefix τ H (solT f E B) = s
  have hsf : s.f = upperTimeExtend τ H (solT f E B).f := by rw [← hs]; rfl
  have hsE : s.E = upperTimeExtend τ H (solT f E B).E := by rw [← hs]; rfl
  have hsB : s.B = upperTimeExtend τ H (solT f E B).B := by rw [← hs]; rfl
  have hf' : ContDiffOn ℝ 1 s.f (Hs Phase) := by
    rw [hsf]; exact contDiffOn_upperTimeExtend_one hτH hfΦ
  have hE' : ContDiffOn ℝ 1 s.E (Hs Vec) := by
    rw [hsE]; exact contDiffOn_upperTimeExtend_one hτH hEΨ
  have hB' : ContDiffOn ℝ 1 s.B (Hs Vec) := by
    rw [hsB]; exact contDiffOn_upperTimeExtend_one hτH hBΨ
  -- agreement with reader C's solution up to time `τ`
  have hfe : ∀ q : ℝ × V3 × V3, q.1 ≤ τ → fT s q = f q := by
    intro q hq
    show s.f (q.1, eL q.2.1, eL q.2.2) = f q
    rw [hsf, upperTimeExtend_eq hτH hq]
    simp [solT]
  have hEe : ∀ q : ℝ × V3, q.1 ≤ τ → ET s.E q = E q := by
    intro q hq
    show eL.symm (s.E (q.1, eL q.2)) = E q
    rw [hsE, upperTimeExtend_eq hτH hq]
    simp [solT]
  have hBe : ∀ q : ℝ × V3, q.1 ≤ τ → ET s.B q = B q := by
    intro q hq
    show eL.symm (s.B (q.1, eL q.2)) = B q
    rw [hsB, upperTimeExtend_eq hτH hq]
    simp [solT]
  -- compact support
  have hcpt : CompactOnFiniteHorizons s := by
    intro T' _
    obtain ⟨K, hK, hKs⟩ := h.f_supp H ⟨hH, hHT⟩
    have hK' : IsCompact ((fun z : V3 × V3 => (eL z.1, eL z.2)) '' K) := hK.image (by fun_prop)
    refine ⟨_, hK', fun t ht => closure_minimal (fun z hz => ?_) hK'.isClosed⟩
    have hz2 : upperTimeCut τ H t * f (t, eL.symm z.1, eL.symm z.2) ≠ 0 := by
      have hz3 : s.f (t, z) ≠ 0 := hz
      rw [hsf] at hz3; exact hz3
    have htH : t ≤ H := by
      by_contra hlt
      rw [upperTimeCut_zero hτH (by linarith)] at hz2
      exact hz2 (zero_mul _)
    exact ⟨(eL.symm z.1, eL.symm z.2),
      hKs t ⟨ht.1, htH.trans_lt hHT⟩ htH _ _ (right_ne_zero_of_mul hz2), by simp⟩
  -- the equations before `τ`
  have heq : EquationsBefore s τ := by
    intro t ht htτ
    have htT : t ∈ Ico 0 T := ⟨ht, by linarith⟩
    have ht0 : t ∈ Ici (0 : ℝ) := ht
    have hSP : ∀ q : ℝ × V3 × V3, q.1 < τ →
        (q ∈ ReaderC.DomP (Ici 0) ↔ q ∈ ReaderC.DomP (Ico 0 T)) := by
      intro q hq
      simp only [ReaderC.DomP, mem_setOf_eq, mem_Ici, mem_Ico]
      exact ⟨fun h0 => ⟨h0, by linarith⟩, fun h0 => h0.1⟩
    have hSX : ∀ q : ℝ × V3, q.1 < τ →
        (q ∈ ReaderC.DomX (Ici 0) ↔ q ∈ ReaderC.DomX (Ico 0 T)) := by
      intro q hq
      simp only [ReaderC.DomX, mem_setOf_eq, mem_Ici, mem_Ico]
      exact ⟨fun h0 => ⟨h0, by linarith⟩, fun h0 => h0.1⟩
    have hP : ∀ x v w, ReaderC.pdP (Ici 0) (fT s) t x v w = ReaderC.pdP (Ico 0 T) f t x v w := by
      intro x v w
      unfold ReaderC.pdP
      rw [fdw_local (p := (t, x, v)) htτ (fun q hq => hfe q hq.le) hSP]
    have hX : ∀ (F : Field) (G : ℝ × V3 → V3), (∀ q : ℝ × V3, q.1 ≤ τ → ET F q = G q) →
        ∀ i x w, ReaderC.pdX (Ici 0) (fun q => ET F q i) t x w =
          ReaderC.pdX (Ico 0 T) (fun q => G q i) t x w := by
      intro F G hFG i x w
      unfold ReaderC.pdX
      rw [fdw_local (p := (t, x)) htτ (fun q hq => congrFun (hFG q hq.le) i) hSX]
    have hdF : ∀ (F : Field) (G : ℝ × V3 → V3), (∀ q : ℝ × V3, q.1 ≤ τ → ET F q = G q) →
        ∀ i j x, ReaderC.dF (Ici 0) (ET F) i j t x = ReaderC.dF (Ico 0 T) G i j t x := by
      intro F G hFG i j x
      unfold ReaderC.dF
      exact hX F G hFG i x _
    have hcurl : ∀ (F : Field) (G : ℝ × V3 → V3), (∀ q : ℝ × V3, q.1 ≤ τ → ET F q = G q) →
        ∀ x, ReaderC.curlF (Ici 0) (ET F) t x = ReaderC.curlF (Ico 0 T) G t x := by
      intro F G hFG x
      unfold ReaderC.curlF
      simp only [hdF F G hFG]
    have hdiv : ∀ (F : Field) (G : ℝ × V3 → V3), (∀ q : ℝ × V3, q.1 ≤ τ → ET F q = G q) →
        ∀ x, ReaderC.divF (Ici 0) (ET F) t x = ReaderC.divF (Ico 0 T) G t x := by
      intro F G hFG x
      unfold ReaderC.divF
      simp only [hdF F G hFG]
    have hint : ∀ x i, (∫ v, ReaderC.uf v i * f (t, x, v)) = ∫ v, ReaderC.uf v i * fT s (t, x, v) := by
      intro x i
      congr 1; funext v
      rw [hfe (t, x, v) htτ.le]
    refine ⟨fun X V => ?_, fun X => ?_, fun X => ?_, fun X => ?_, fun X => ?_⟩
    · have hv := vlasovC_eq hf' ht0 (eL.symm X) (eL.symm V)
      simp only [ContinuousLinearEquiv.apply_symm_apply] at hv
      rw [← hv]
      simp only [hP, hEe (t, eL.symm X) htτ.le, hBe (t, eL.symm X) htτ.le]
      exact h.vlasov t htT (eL.symm X) (eL.symm V)
    · ext i
      have ha := h.ampere t htT (eL.symm X) i
      rw [← hX s.E E hEe, ← hcurl s.B B hBe, hint, dtC_eq hE' ht0, curlC_eq hB' ht0,
        curC_eq (slice_cont hf' ht) (slice_cs hcpt ht)] at ha
      simp only [ContinuousLinearEquiv.apply_symm_apply, eL_symm_apply] at ha
      first
      | (simp only [PiLp.sub_apply, PiLp.neg_apply]; exact ha)
      | simpa using ha
    · ext i
      have ha := h.faraday t htT (eL.symm X) i
      rw [← hX s.B B hBe, ← hcurl s.E E hEe, dtC_eq hB' ht0, curlC_eq hE' ht0] at ha
      simp only [ContinuousLinearEquiv.apply_symm_apply, eL_symm_apply] at ha
      first
      | (simp only [PiLp.add_apply, PiLp.zero_apply]; exact ha)
      | simpa using ha
    · have hg := h.gauss t htT (eL.symm X)
      rw [← hdiv s.E E hEe, divC_eq hE' ht0] at hg
      have hr := rhoA_eq s t (eL.symm X)
      have hr2 : (∫ v, f (t, eL.symm X, v)) = ReaderA.Vlasov.rho (fT s) t (eL.symm X) := by
        unfold ReaderA.Vlasov.rho
        congr 1; funext v
        exact (hfe (t, eL.symm X, v) htτ.le).symm
      rw [hr2, hr] at hg
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hg
    · have hg := h.divB t htT (eL.symm X)
      rw [← hdiv s.B B hBe, divC_eq hB' ht0] at hg
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hg
  refine ⟨hf', hE', hB', fun t ht z => ?_, ?_, ?_, hcpt, heq, fun z => ?_, fun x => ?_,
    fun x => ?_⟩
  · rw [hsf]
    by_cases htH : t ≤ H
    · exact mul_nonneg (upperTimeCut_nonneg τ H t)
        (h.f_nonneg (t, eL.symm z.1, eL.symm z.2) (⟨ht, htH.trans_lt hHT⟩ : t ∈ Ico 0 T))
    · simp only [upperTimeExtend, upperTimeCut_zero hτH (show (τ + H) / 2 ≤ t by linarith),
        zero_smul, le_refl]
  · rw [hsE]; exact timeContinuousL2_upperTimeExtend hτH hH (tcl2_prefix hH hHT h.E_L2 h.E_cont)
  · rw [hsB]; exact timeContinuousL2_upperTimeExtend hτH hH (tcl2_prefix hH hHT h.B_L2 h.B_cont)
  · rw [hsf, upperTimeExtend_eq hτH hτ]
    show f (0, eL.symm z.1, eL.symm z.2) = f0 (eL.symm z.1) (eL.symm z.2)
    exact (h.init hT0).1 _ _
  · rw [hsE, upperTimeExtend_eq hτH hτ]
    show eL (E (0, eL.symm x)) = eL (E0 (eL.symm x))
    rw [(h.init hT0).2.1]
  · rw [hsB, upperTimeExtend_eq hτH hτ]
    show eL (B (0, eL.symm x)) = eL (B0 (eL.symm x))
    rw [(h.init hT0).2.2]

/-- Reader C's local uniqueness, from the library's `classical_unique_before`. -/
theorem localUniquenessC : LocalUniquenessC := by
  intro f0 E0 B0 _hd T1 T2 f1 f2 E1 E2 B1 B2 h1 h2 t ht
  obtain ⟨⟨ht0, ht1⟩, -, ht2⟩ := ht
  obtain ⟨H, htH, hHm⟩ := exists_between (lt_min ht1 ht2)
  have hc1 := classicalBefore_of_C h1 ht0 htH (hHm.trans_le (min_le_left _ _))
  have hc2 := classicalBefore_of_C h2 ht0 htH (hHm.trans_le (min_le_right _ _))
  obtain ⟨hf, hE, hB⟩ := classical_unique_before hc1 hc2 ht0 le_rfl
  have e1 := cutoffPrefix_eq htH le_rfl (solT f1 E1 B1)
  have e2 := cutoffPrefix_eq htH le_rfl (solT f2 E2 B2)
  refine ⟨fun x v => ?_, fun x => ?_, fun x => ?_⟩
  · have h3 := (e1.1 (eL x, eL v)).symm.trans ((hf (eL x, eL v)).trans (e2.1 (eL x, eL v)))
    simpa [solT] using h3
  · have h3 := (e1.2.1 (eL x)).symm.trans ((hE (eL x)).trans (e2.2.1 (eL x)))
    simpa [solT] using h3
  · have h3 := (e1.2.2 (eL x)).symm.trans ((hB (eL x)).trans (e2.2.2 (eL x)))
    simpa [solT] using h3

end VlasovTransport

namespace VlasovClosure

/-- Reader C's whole theorem (existence, smoothness on `[0, T]`, compact support, and uniqueness
among classical solutions on `[0, T₁)`, `[0, T₂)`), unconditionally. -/
theorem closure_C_thm_global_lib : type_of% @ReaderC.reading_thm_global :=
  VlasovTransport.closure_C_thm_global_of_local VlasovTransport.localUniquenessC

end VlasovClosure

#print axioms VlasovTransport.localUniquenessC
#print axioms VlasovClosure.closure_C_thm_global_lib
