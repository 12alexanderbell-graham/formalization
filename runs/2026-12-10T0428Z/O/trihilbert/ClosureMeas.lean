import Readings.trihilbert

/-! # Target O, family O90: reader C's literal `Measurable (B_*)` is FALSE as written (run 2026-12-10T0428Z).

Reader C states "the supremum is measurable" as `Measurable (ReaderC.Bstar F G)` for arbitrary representatives
`F, G` of `L^3` classes (its own comment 4 flags that this may be stronger than the text). Readers A and B, and the
frozen statement, say `AEMeasurable` (closed in run 2026-12-02T0628Z). The literal statement fails:

* the Cantor set `C` is Lebesgue-null (`volume_cantorSet`) and has `2^ℵ₀` points (`cantorSetHomeomorphNatToBool`),
  while `ℝ` has at most `𝔠` Borel sets (`cardinal_measurableSet_le_continuum`), so some `E ⊆ C` is not Borel;
* `F(u, y) = 1` if `y ∈ E` and `u > 0` (else `0`) and `G(x, w) = 1` if `x = 0` (else `0`) vanish a.e. (supported in
  `ℝ × C` and `{0} × ℝ`), so both are in `L^3`;
* at `(0, y)`: if `y ∉ E` every truncation is `0`, so `B_*(0, y) = 0`; if `y ∈ E` then
  `B_{1,2}(0, y) = ∫_{1<t<2} dt/t = log 2 ≠ 0`, so `B_*(0, y) > 0`;
* hence `{y | B_*(0, y) ≠ 0} = E` is not Borel, and `y ↦ B_*(0, y)` (a section of `B_*`) is not measurable.

Only Mathlib and the reading's own definitions are used. -/

open MeasureTheory Set Cardinal
open scoped ENNReal

namespace TargetO.TriHilbertMeas

/-! ## The Cantor set is null and has a non-Borel subset -/

theorem image_div (P : Set ℝ) : (· / 3) '' P = (fun x : ℝ => 3 * x) ⁻¹' P := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; show 3 * (x / 3) ∈ P; rwa [mul_div_cancel₀ x (by norm_num : (3 : ℝ) ≠ 0)]
  · intro hy; exact ⟨3 * y, hy, by ring⟩

theorem image_aff (P : Set ℝ) :
    (fun x : ℝ => (2 + x) / 3) '' P = (fun x : ℝ => 3 * x) ⁻¹' ((fun z : ℝ => z + (-2)) ⁻¹' P) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; show 3 * ((2 + x) / 3) + -2 ∈ P; convert hx using 1; ring
  · intro hy; exact ⟨3 * y + -2, hy, by ring⟩

theorem volume_pre (n : ℕ) : volume (preCantorSet n) ≤ ENNReal.ofReal (2 / 3) ^ n := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    rw [preCantorSet_succ, image_div, image_aff]
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_preimage_mul_left (by norm_num), Real.volume_preimage_mul_left (by norm_num),
      measure_preimage_add_right, ← two_mul, ← mul_assoc, pow_succ', abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)]
    gcongr
    rw [show (2 / 3 : ℝ) = 2 * 3⁻¹ by norm_num, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem volume_cantorSet : volume cantorSet = 0 := by
  have hlt : ENNReal.ofReal (2 / 3) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) fun n => ?_) bot_le
  exact (measure_mono (iInter_subset _ n)).trans (volume_pre n)

theorem card_measurableSet : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
  have hc : (⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) b}).Countable :=
    countable_iUnion fun a => countable_iUnion fun b => countable_iUnion fun _ => countable_singleton _
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum (α := ℝ)
    ((Cardinal.mk_le_aleph0_iff.2 hc.to_subtype).trans Cardinal.aleph0_le_continuum)
  rw [← Real.borel_eq_generateFrom_Ioo_rat, ← BorelSpace.measurable_eq] at h
  exact h

theorem card_cantorSet : 𝔠 ≤ #cantorSet := by
  rw [Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv]
  simp

theorem exists_nonmeasurable : ∃ E ⊆ cantorSet, ¬ MeasurableSet E := by
  by_contra! h
  let f : Set cantorSet → {t : Set ℝ | MeasurableSet t} := fun E =>
    ⟨Subtype.val '' E, h _ (Subtype.coe_image_subset _ _)⟩
  have hf : Function.Injective f := fun E E' hE =>
    Subtype.val_injective.image_injective (congrArg Subtype.val hE)
  have h1 := Cardinal.mk_le_of_injective hf
  rw [Cardinal.mk_set] at h1
  have h2 : (2 : Cardinal) ^ 𝔠 ≤ 2 ^ #cantorSet := Cardinal.power_le_power_left two_ne_zero card_cantorSet
  exact absurd ((h2.trans h1).trans card_measurableSet) (not_le.2 (Cardinal.cantor 𝔠))

/-! ## The counterexample -/

theorem ae_zero_of_subset {F : ℝ × ℝ → ℂ} {N : Set (ℝ × ℝ)} (hN : volume N = 0)
    (h : ∀ p, F p ≠ 0 → p ∈ N) : MemLp F 3 volume := by
  have hae : (0 : ℝ × ℝ → ℂ) =ᵐ[volume] F := by
    refine (measure_mono_null (fun p hp => h p (Ne.symm hp)) hN : volume {p | (0 : ℝ × ℝ → ℂ) p ≠ F p} = 0)
  exact MemLp.zero.ae_eq hae

theorem gap_C_bstar_measurable : ¬ (type_of% @ReaderC.reading_trihilbert_bstar_measurable) := by
  intro hR
  obtain ⟨E, hEC, hE⟩ := exists_nonmeasurable
  classical
  let F : ℝ × ℝ → ℂ := fun p => if p.2 ∈ E ∧ 0 < p.1 then 1 else 0
  let G : ℝ × ℝ → ℂ := fun p => if p.1 = 0 then 1 else 0
  have hF : MemLp F 3 volume := by
    refine ae_zero_of_subset (N := (Set.univ : Set ℝ) ×ˢ cantorSet) ?_ fun p hp => ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, volume_cantorSet, mul_zero]
    · by_contra hn
      exact hp (if_neg fun h' => hn ⟨Set.mem_univ _, hEC h'.1⟩)
  have hG : MemLp G 3 volume := by
    refine ae_zero_of_subset (N := ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ?_ fun p hp => ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · by_contra hn
      exact hp (if_neg fun h' => hn ⟨h', Set.mem_univ _⟩)
  have hm := hR F G hF hG
  -- the section `y ↦ B_*(0, y)`
  have zero_of : ∀ y, y ∉ E → ReaderC.Bstar F G (0, y) = 0 := by
    intro y hy
    have : ∀ ε R : ℝ, ReaderC.B ε R F G (0, y) = 0 := by
      intro ε R
      unfold ReaderC.B
      simp [F, hy]
    simp [ReaderC.Bstar, this]
  have pos_of : ∀ y, y ∈ E → ReaderC.Bstar F G (0, y) ≠ 0 := by
    intro y hy
    have hB : ReaderC.B 1 2 F G (0, y) = ((Real.log 2 : ℝ) : ℂ) := by
      unfold ReaderC.B
      have e : ∀ t : ℝ, F ((0, y).1 + t, (0, y).2) * G ((0, y).1, (0, y).2 + t) * ((t⁻¹ : ℝ) : ℂ) =
          (Ioi (0 : ℝ)).indicator (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) t := by
        intro t
        by_cases ht : 0 < t
        · simp [F, G, hy, ht]
        · simp [F, G, ht]
      simp_rw [e]
      rw [setIntegral_indicator measurableSet_Ioi]
      have hs : ReaderC.truncSet 1 2 ∩ Ioi 0 = Ioo 1 2 := by
        ext t
        simp only [ReaderC.truncSet, mem_inter_iff, mem_setOf_eq, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; rw [abs_of_pos h3] at h1 h2; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have h3 : (0 : ℝ) < t := by linarith
          rw [abs_of_pos h3]; exact ⟨⟨h1, h2⟩, h3⟩
      rw [hs, integral_complex_ofReal (f := fun x : ℝ => x⁻¹), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        integral_inv_of_pos (by norm_num) (by norm_num), div_one]
    have hne : (0 : ℝ≥0∞) < ENNReal.ofReal ‖ReaderC.B 1 2 F G (0, y)‖ := by
      rw [hB, ENNReal.ofReal_pos, norm_pos_iff, Complex.ofReal_ne_zero]
      exact (Real.log_pos one_lt_two).ne'
    refine (lt_of_lt_of_le hne ?_).ne'
    exact le_iSup_of_le (1 : ℝ) (le_iSup_of_le (2 : ℝ) (le_iSup_of_le one_pos (le_iSup_of_le one_lt_two le_rfl)))
  have hset : (fun y : ℝ => ReaderC.Bstar F G (0, y)) ⁻¹' {0}ᶜ = E := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    by_cases hy : y ∈ E
    · exact ⟨fun _ => hy, fun _ => pos_of y hy⟩
    · exact ⟨fun h => absurd (zero_of y hy) h, fun h => absurd h hy⟩
  apply hE
  rw [← hset]
  exact (hm.comp measurable_prodMk_left) (measurableSet_singleton 0).compl

end TargetO.TriHilbertMeas

#print axioms TargetO.TriHilbertMeas.gap_C_bstar_measurable
