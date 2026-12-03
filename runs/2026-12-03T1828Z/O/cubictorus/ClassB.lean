import Closure.CubicTorusClassCore

/-!
# O126: reader B's classification readings (target O, run 2026-12-03T1828Z)

Closed against the frozen `OAI.CubicTorus.unit_cubic_isoperimetric` through the shared core
(`minimizer_B_iff`: the frozen equality class written with reader B's own three regions):
`readingClassification`, `readingListedAreMinimizers`, `readingEndpoints`,
`readingComplementClassification`. Reader B's isometries (`IsTorusIso`) are exactly the lift class
(`isTorusIso_iff`).
-/

set_option autoImplicit false

open MeasureTheory Set

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

theorem lat_mem (z : Fin 3 → ℤ) : ReaderB.lat z ∈ ReaderA.lattice := by
  rw [lat_eq]; exact ivec_mem z

theorem mem_lattice_iff_lat (v : Cover) : v ∈ ReaderA.lattice ↔ ∃ z, v = ReaderB.lat z := by
  rw [mem_lattice_iff]
  refine exists_congr fun z => ?_
  rw [lat_eq]; rfl

theorem isTorusIso_iff (g : Cover ≃ᵢ Cover) :
    ReaderB.IsTorusIso g ↔ ReaderA.IsTorusIsometryLift g := by
  constructor
  · rintro ⟨h1, h2⟩ x n hn
    obtain ⟨z, rfl⟩ := (mem_lattice_iff_lat n).1 hn
    have hz : ∃ z', x + ReaderB.lat z - x = ReaderB.lat z' := ⟨z, by abel⟩
    obtain ⟨a, ha⟩ := h1 _ _ hz
    obtain ⟨b, hb⟩ := h2 _ _ hz
    exact ⟨ha ▸ lat_mem a, hb ▸ lat_mem b⟩
  · intro hg
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · obtain ⟨z, hz⟩ := hxy
      have := (hg y (x - y) (by rw [hz]; exact lat_mem z)).1
      rw [add_sub_cancel] at this
      exact (mem_lattice_iff_lat _).1 this |>.imp fun _ h => h
    · obtain ⟨z, hz⟩ := hxy
      have := (hg y (x - y) (by rw [hz]; exact lat_mem z)).2
      rw [add_sub_cancel] at this
      exact (mem_lattice_iff_lat _).1 this |>.imp fun _ h => h

theorem goodB_of_isMin {V : ℝ} {E : Set Cover} (h : ReaderB.IsMin V E) : GoodB E :=
  ⟨h.1.1, h.1.2.1⟩

/-- Reader B's minimizers are the frozen minimizers, in lift form. -/
theorem isMinB_iff_frozen {V : ℝ} (hV : V ∈ Ioo (0 : ℝ) 1) {E : Set Cover} (hE : GoodB E) :
    ReaderB.IsMin V E ↔ IsMinimizerAt V (quotientMap '' E) := by
  rw [isMinB_iff]; exact bridgeB.rmin_iff hV hE

theorem preimage_image_B {E : Set Cover} (hE : GoodB E) :
    quotientMap ⁻¹' (quotientMap '' E) = E := preimage_image_q (saturated_of_goodB hE)

theorem equiv_of {E R : Set Cover} {g : Cover ≃ᵢ Cover} (hg : ReaderA.IsTorusIsometryLift g)
    (h : E =ᵐ[volume] g '' R) : ReaderB.Equiv E R := ⟨g, (isTorusIso_iff g).2 hg, h⟩

theorem closure_B_readingClassification : type_of% @ReaderB.readingClassification := by
  intro V hV E hE
  have hG := goodB_of_isMin hE
  have hV' : V ∈ Ioo (0 : ℝ) 1 := ⟨hV.1, by linarith [hV.2]⟩
  have hm := (isMinB_iff_frozen hV' hG).1 hE
  rw [minimizer_B_iff hV.1 hV.2, preimage_image_B hG] at hm
  rcases hm with ⟨a, g, hg, h⟩ | ⟨a, b, g, hg, h⟩ | ⟨a, g, hg, h⟩
  · exact Or.inl ⟨a, equiv_of hg h⟩
  · exact Or.inr (Or.inl ⟨a, b, equiv_of hg h⟩)
  · exact Or.inr (Or.inr ⟨a, equiv_of hg h⟩)

theorem listed_min {V : ℝ} (hV : V ∈ Set.Ioc (0 : ℝ) (1 / 2)) {R : Set Cover} (hR : GoodB R)
    (hfrozen : IsMinimizerAt V (quotientMap '' R)) : ReaderB.IsMin V R :=
  (isMinB_iff_frozen ⟨hV.1, by linarith [hV.2]⟩ hR).2 hfrozen

theorem refl_ae (R : Set Cover) :
    quotientMap ⁻¹' (quotientMap '' R) = R → quotientMap ⁻¹' (quotientMap '' R) =ᵐ[volume]
      (IsometryEquiv.refl Cover) '' R := by
  intro h
  rw [h, show ((IsometryEquiv.refl Cover) : Cover → Cover) = id from rfl, image_id]

theorem closure_B_readingListedAreMinimizers :
    type_of% @ReaderB.readingListedAreMinimizers := by
  intro V hV
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · refine listed_min hV (goodB_ballR V) ((minimizer_B_iff hV.1 hV.2 _).2 (Or.inl ⟨h1, _, lift_refl,
      refl_ae _ (preimage_image_B (goodB_ballR V))⟩))
  · refine listed_min hV (goodB_tubeR V) ((minimizer_B_iff hV.1 hV.2 _).2 (Or.inr (Or.inl ⟨h1, h2,
      _, lift_refl, refl_ae _ (preimage_image_B (goodB_tubeR V))⟩)))
  · refine listed_min hV (goodB_slabR V) ((minimizer_B_iff hV.1 hV.2 _).2 (Or.inr (Or.inr ⟨h1,
      _, lift_refl, refl_ae _ (preimage_image_B (goodB_slabR V))⟩)))

theorem pi_facts : 4 * Real.pi / 81 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 1 / 2 ∧ 0 < 4 * Real.pi / 81 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  have hp := Real.pi_pos
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_le_div_iff₀ (by norm_num) hp]; nlinarith
  · rw [div_le_div_iff₀ hp (by norm_num)]; linarith

theorem closure_B_readingEndpoints : type_of% @ReaderB.readingEndpoints := by
  obtain ⟨h1, h2, h3⟩ := pi_facts
  have hpi := Real.pi_pos
  have hA : 4 * Real.pi / 81 ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨h3, h1.trans h2⟩
  have hB : 1 / Real.pi ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by positivity, h2⟩
  have LA := closure_B_readingListedAreMinimizers _ hA
  have LB := closure_B_readingListedAreMinimizers _ hB
  exact ⟨⟨LA.1 le_rfl, LA.2.1 le_rfl h1⟩, ⟨LB.2.1 h1 le_rfl, LB.2.2 le_rfl⟩⟩

theorem closure_B_readingComplementClassification :
    type_of% @ReaderB.readingComplementClassification := by
  intro V hV E hE
  have hc := (closure_B_readingComplement V hV E).1 hE
  exact closure_B_readingClassification (1 - V) ⟨by linarith [hV.2], by linarith [hV.1]⟩ Eᶜ hc


/-! ### No further equality cases: the three types are not congruent

A periodized ball of radius `ρ < 1/2` (in any dimension) is not a.e. invariant under translations
along any nonzero vector (`escape`: an explicit open set enters the translate and misses the set).
Reader B's slab is invariant along `e₁, e₂` and its tube along `e₂`; an isometric image carries
these invariances along the linear part. Hence ball, tube and slab are pairwise not a.e. congruent
(`ball_not_congr`, `tube_not_congr_slab`), which gives `readingNoFurther`. -/

section escape
variable {n : ℕ}

/-- Integer vectors of `EuclideanSpace ℝ (Fin n)`. -/
def zvec (m : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (m i : ℝ))

theorem zvec_zero : zvec (0 : Fin n → ℤ) = 0 := by ext i; simp [zvec]

theorem zvec_norm_ge_one (m : Fin n → ℤ) (hm : m ≠ 0) : 1 ≤ ‖zvec m‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
    have : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
    exact_mod_cast this
  calc (1 : ℝ) ≤ |(m i : ℝ)| := h1
    _ = ‖(zvec m) i‖ := by simp [zvec, Real.norm_eq_abs]
    _ ≤ ‖zvec m‖ := PiLp.norm_apply_le (zvec m) i

/-- The periodized open ball of radius `ρ`. -/
def pball (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {y | ∃ m, ‖y - zvec m‖ < ρ}

theorem escape {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (w : EuclideanSpace ℝ (Fin n))
    (hw : ‖w‖ = 1) :
    ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ O.Nonempty ∧
      O ⊆ (fun y => y - (ρ * (1 - 2 * ρ)) • w) ⁻¹' pball ρ \ pball ρ := by
  set s := ρ * (1 - 2 * ρ) with hs
  have hs0 : 0 < s := by rw [hs]; nlinarith
  have hs1 : s < 2 * ρ := by rw [hs]; nlinarith
  have hs2 : s ≤ 1 - 2 * ρ := by rw [hs]; nlinarith
  set p := (ρ + s / 2) • w with hp
  have hpn : ‖p‖ = ρ + s / 2 := by
    rw [hp, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨Metric.ball p (s / 2), Metric.isOpen_ball, ⟨p, Metric.mem_ball_self (by linarith)⟩, ?_⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rw [zvec_zero, sub_zero]
    have h1 : y - s • w = (y - p) + (p - s • w) := by abel
    have h2 : p - s • w = (ρ - s / 2) • w := by rw [hp, ← sub_smul]; congr 1; ring
    have h3 : ‖(ρ - s / 2) • w‖ = ρ - s / 2 := by
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    calc ‖y - s • w‖ ≤ ‖y - p‖ + ‖p - s • w‖ := by rw [h1]; exact norm_add_le _ _
      _ < s / 2 + (ρ - s / 2) := by rw [h2, h3]; linarith
      _ = ρ := by ring
  · rintro ⟨m, hm⟩
    have hy' : ρ < ‖y‖ := by
      have := norm_sub_norm_le p y
      rw [norm_sub_rev] at this
      linarith
    by_cases h0 : m = 0
    · subst h0; rw [zvec_zero, sub_zero] at hm; linarith
    · have h1 := zvec_norm_ge_one m h0
      have h2 : ‖zvec m‖ ≤ ‖y - zvec m‖ + ‖y‖ := by
        have := norm_sub_norm_le (zvec m) y
        rw [norm_sub_rev] at this
        linarith [norm_sub_rev y (zvec m), norm_sub_rev (zvec m) y]
      have h3 : ‖y‖ ≤ ‖p‖ + ‖y - p‖ := by
        have := norm_add_le p (y - p); rwa [add_sub_cancel] at this
      linarith

/-- A periodized ball of radius in `(0, 1/2)` is not a.e. invariant along any nonzero vector. -/
theorem pball_not_inv {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (c : EuclideanSpace ℝ (Fin n))
    (hc : c ≠ 0) :
    ¬ ∀ t : ℝ, (fun y => y - t • c) ⁻¹' pball ρ =ᵐ[volume] pball ρ := by
  intro h
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set w := ‖c‖⁻¹ • c
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
  obtain ⟨O, hO, hOn, hOs⟩ := escape hρ hρ2 w hw
  have ht : (ρ * (1 - 2 * ρ) * ‖c‖⁻¹) • c = (ρ * (1 - 2 * ρ)) • w := by
    rw [smul_smul]
  have h0 := h (ρ * (1 - 2 * ρ) * ‖c‖⁻¹)
  rw [ht] at h0
  have hnull : volume ((fun y => y - (ρ * (1 - 2 * ρ)) • w) ⁻¹' pball ρ \ pball ρ) = 0 :=
    (ae_eq_set.1 h0).1
  exact (hO.measure_pos volume hOn).ne' (measure_mono_null hOs hnull)

end escape

/-! #### Reader B's regions as periodized balls -/

theorem ballR_eq (V : ℝ) :
    ReaderB.ballR V = pball (n := 3) ((3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3)) := by
  ext x
  simp only [ReaderB.ballR, pball, mem_setOf_eq, lat_eq]
  rfl

/-- Projection to the first two coordinates. -/
def pr2 : Cover →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

theorem pr2_apply0 (x : Cover) : pr2 x 0 = x 0 := by simp [pr2]

theorem pr2_apply1 (x : Cover) : pr2 x 1 = x 1 := by simp [pr2]

theorem tubeR_eq (V : ℝ) : ReaderB.tubeR V = pr2 ⁻¹' pball (Real.sqrt (V / Real.pi)) := by
  ext x
  simp only [ReaderB.tubeR, pball, mem_setOf_eq, mem_preimage]
  have key : ∀ m : Fin 2 → ℤ, ‖pr2 x - zvec m‖ ^ 2 = (x 0 - m 0) ^ 2 + (x 1 - m 1) ^ 2 := by
    intro m
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [zvec, pr2_apply0, pr2_apply1, Real.norm_eq_abs, sq_abs]
  have hs : 0 ≤ Real.sqrt (V / Real.pi) := Real.sqrt_nonneg _
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨![a, b], ?_⟩
    have := key ![a, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [← this] at h
    exact lt_of_pow_lt_pow_left₀ 2 hs h
  · rintro ⟨m, h⟩
    refine ⟨m 0, m 1, ?_⟩
    rw [← key m]
    exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero

theorem tube_not_inv {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) (c : Cover) (hc : pr2 c ≠ 0) :
    ¬ ∀ t : ℝ, (fun y => y - t • c) ⁻¹' (pr2 ⁻¹' pball ρ) =ᵐ[volume] pr2 ⁻¹' pball ρ := by
  intro h
  have hcn : 0 < ‖pr2 c‖ := norm_pos_iff.mpr hc
  set w := ‖pr2 c‖⁻¹ • pr2 c
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
  obtain ⟨O, hO, hOn, hOs⟩ := escape hρ hρ2 w hw
  set t := ρ * (1 - 2 * ρ) * ‖pr2 c‖⁻¹
  have ht : pr2 (t • c) = (ρ * (1 - 2 * ρ)) • w := by
    rw [map_smul, smul_smul]
  have h0 := h t
  have hnull : volume ((fun y => y - t • c) ⁻¹' (pr2 ⁻¹' pball ρ) \ pr2 ⁻¹' pball ρ) = 0 :=
    (ae_eq_set.1 h0).1
  have hsub : pr2 ⁻¹' O ⊆ (fun y => y - t • c) ⁻¹' (pr2 ⁻¹' pball ρ) \ pr2 ⁻¹' pball ρ := by
    intro y hy
    have := hOs hy
    refine ⟨?_, this.2⟩
    have e : pr2 (y - t • c) = pr2 y - (ρ * (1 - 2 * ρ)) • w := by rw [map_sub, ht]
    show pr2 (y - t • c) ∈ pball ρ
    rw [e]; exact this.1
  have hOpen : IsOpen (pr2 ⁻¹' O) := hO.preimage pr2.continuous
  have hne : (pr2 ⁻¹' O).Nonempty := by
    obtain ⟨v, hv⟩ := hOn
    refine ⟨WithLp.toLp 2 (fun i => if i = 0 then v 0 else if i = 1 then v 1 else 0), ?_⟩
    show pr2 _ ∈ O
    convert hv using 1
    ext i; fin_cases i <;> simp [pr2_apply0, pr2_apply1]
  exact (hOpen.measure_pos volume hne).ne' (measure_mono_null hsub hnull)

/-! #### Invariance carried by an isometry -/

theorem isom_affine (g : Cover ≃ᵢ Cover) :
    ∃ L : Cover ≃ₗᵢ[ℝ] Cover, ∀ x, g x = L x + g 0 := by
  let g0 : Cover ≃ᵢ Cover := g.trans (IsometryEquiv.addRight (-g 0))
  have h0 : g0 0 = 0 := by simp [g0]
  refine ⟨g0.toRealLinearIsometryEquivOfMapZero h0, fun x => ?_⟩
  simp [g0]

/-- If `R =ᵐ k '' S` and `S` is invariant along `u`, then `R` is a.e. invariant along `L u`. -/
theorem ae_inv_of_congr {S R : Set Cover} {u : Cover}
    (hS : ∀ t : ℝ, (fun y => y - t • u) ⁻¹' S = S) (k : Cover ≃ᵢ Cover) (L : Cover ≃ₗᵢ[ℝ] Cover)
    (hL : ∀ x, k x = L x + k 0) (h : R =ᵐ[volume] k '' S) (t : ℝ) :
    (fun y => y - t • L u) ⁻¹' R =ᵐ[volume] R := by
  have hk : (fun y => y - t • L u) ⁻¹' (k '' S) = k '' S := by
    ext y
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x + t • u, ?_, ?_⟩
      · have := hS (-t)
        rw [← this] at hx
        simpa [sub_neg_eq_add] using hx
      · rw [hL] at hxy ⊢
        rw [map_add, map_smul]
        rw [← sub_eq_iff_eq_add.mpr hxy.symm]
        abel
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x - t • u, ?_, ?_⟩
      · have := hS t
        rw [← this] at hx
        exact hx
      · rw [hL] at hxy ⊢
        rw [map_sub, map_smul, ← hxy]
        abel
  have hpre : (fun y => y - t • L u) ⁻¹' R =ᵐ[volume] (fun y => y - t • L u) ⁻¹' (k '' S) := by
    have hm : MeasurePreserving (fun y : Cover => y - t • L u) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-(t • L u))
    exact hm.quasiMeasurePreserving.preimage_ae_eq h
  rw [hk] at hpre
  exact hpre.trans h.symm

theorem slabR_inv (V : ℝ) (j : Fin 3) (hj : j ≠ 0) (t : ℝ) :
    (fun y => y - t • EuclideanSpace.single j (1 : ℝ)) ⁻¹' ReaderB.slabR V = ReaderB.slabR V := by
  ext y
  simp [ReaderB.slabR, Ne.symm hj]

theorem tubeR_inv (V : ℝ) (t : ℝ) :
    (fun y => y - t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⁻¹' ReaderB.tubeR V =
      ReaderB.tubeR V := by
  ext y
  simp [ReaderB.tubeR]

/-! #### Radii -/

theorem ball_radius {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) :
    0 < (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3) ∧
      (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3) < 1 / 2 := by
  have hp := Real.pi_pos
  have h3 := Real.pi_gt_three
  have ha : 0 < 3 * V / (4 * Real.pi) := by positivity
  refine ⟨Real.rpow_pos_of_pos ha _, ?_⟩
  set r := (3 * V / (4 * Real.pi)) ^ ((1 : ℝ) / 3)
  have hr0 : 0 ≤ r := Real.rpow_nonneg ha.le _
  have hr3 : r ^ 3 = 3 * V / (4 * Real.pi) := by
    have := Real.rpow_inv_natCast_pow (x := 3 * V / (4 * Real.pi)) (n := 3) ha.le (by norm_num)
    have e3 : ((3 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 3 := by norm_num
    rw [e3] at this
    exact this
  have hlt : 3 * V / (4 * Real.pi) < 1 / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  by_contra h
  rw [not_lt] at h
  nlinarith [mul_nonneg hr0 hr0]

theorem tube_radius {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) :
    0 < Real.sqrt (V / Real.pi) ∧ Real.sqrt (V / Real.pi) < 1 / 2 := by
  have hp := Real.pi_pos
  have h3 := Real.pi_gt_three
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hp]
  nlinarith

/-! #### The three types are pairwise not congruent -/

theorem single_ne_zero (j : Fin 3) : EuclideanSpace.single j (1 : ℝ) ≠ 0 := by
  intro h
  have := congrArg (fun v : Cover => v j) h
  simp at this

/-- A ball is not a.e. an isometric image of a set invariant along a nonzero vector. -/
theorem ball_not_congr {V : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) {S : Set Cover} {u : Cover}
    (hu : u ≠ 0) (hS : ∀ t : ℝ, (fun y => y - t • u) ⁻¹' S = S) (k : Cover ≃ᵢ Cover) :
    ¬ ReaderB.ballR V =ᵐ[volume] k '' S := by
  intro h
  obtain ⟨L, hL⟩ := isom_affine k
  obtain ⟨hr0, hr1⟩ := ball_radius hV0 hV1
  have hLu : L u ≠ 0 := by
    intro h0; exact hu (L.injective (by rw [h0, map_zero]))
  apply pball_not_inv hr0 hr1 (L u) hLu
  intro t
  rw [← ballR_eq]
  exact ae_inv_of_congr hS k L hL h t

theorem pr2_eq_zero {v : Cover} (h : pr2 v = 0) : v 0 = 0 ∧ v 1 = 0 := by
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  simp only [pr2_apply0, pr2_apply1] at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- A tube is not a.e. an isometric image of reader B's slab. -/
theorem tube_not_congr_slab {V W : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1 / 2) (k : Cover ≃ᵢ Cover) :
    ¬ ReaderB.tubeR V =ᵐ[volume] k '' ReaderB.slabR W := by
  intro h
  obtain ⟨L, hL⟩ := isom_affine k
  obtain ⟨hr0, hr1⟩ := tube_radius hV0 hV1
  set e1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  set e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have key : pr2 (L e1) ≠ 0 ∨ pr2 (L e2) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a0, a1⟩ := pr2_eq_zero hcon.1
    obtain ⟨b0, b1⟩ := pr2_eq_zero hcon.2
    have hin : inner ℝ (L e1) (L e2) = inner ℝ e1 e2 := L.inner_map_map e1 e2
    have he : inner ℝ e1 e2 = (0 : ℝ) := by
      simp [e1, e2, EuclideanSpace.inner_single_left]
    have hn1 : ‖L e1‖ ^ 2 = 1 := by rw [L.norm_map]; simp [e1]
    have hn2 : ‖L e2‖ ^ 2 = 1 := by rw [L.norm_map]; simp [e2]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, a0, a1] at hn1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, b0, b1] at hn2
    rw [he, EuclideanSpace.inner_eq_star_dotProduct] at hin
    simp only [norm_zero, Real.norm_eq_abs, sq_abs] at hn1 hn2
    simp [a0, a1, b0, b1, dotProduct, Fin.sum_univ_three] at hin
    rcases hin with h0 | h0
    · rw [h0] at hn2; norm_num at hn2
    · rw [h0] at hn1; norm_num at hn1
  rcases key with hk | hk
  · apply tube_not_inv hr0 hr1 (L e1) hk
    intro t; rw [← tubeR_eq]
    exact ae_inv_of_congr (slabR_inv W 1 (by decide)) k L hL h t
  · apply tube_not_inv hr0 hr1 (L e2) hk
    intro t; rw [← tubeR_eq]
    exact ae_inv_of_congr (slabR_inv W 2 (by decide)) k L hL h t

/-- From two congruences of `E`, a congruence between the regions. -/
theorem congr_regions {E R1 R2 : Set Cover} (h1 : ReaderB.Equiv E R1) (h2 : ReaderB.Equiv E R2) :
    ∃ k : Cover ≃ᵢ Cover, R1 =ᵐ[volume] k '' R2 := by
  obtain ⟨g, -, hg⟩ := h1
  obtain ⟨h, -, hh⟩ := h2
  refine ⟨h.trans g.symm, ?_⟩
  have := isom_image_ae (g := g.symm) (hg.symm.trans hh)
  rw [image_image, image_image] at this
  simp only [IsometryEquiv.symm_apply_apply, image_id'] at this
  exact this

theorem closure_B_readingNoFurther : type_of% @ReaderB.readingNoFurther := by
  intro V hV E hE
  have hc := closure_B_readingClassification V hV E hE
  obtain ⟨hV0, hV1⟩ := hV
  have nb_t : ¬ (ReaderB.Equiv E (ReaderB.ballR V) ∧ ReaderB.Equiv E (ReaderB.tubeR V)) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := congr_regions h1 h2
    exact ball_not_congr hV0 hV1 (single_ne_zero 2) (tubeR_inv V) k hk
  have nb_s : ¬ (ReaderB.Equiv E (ReaderB.ballR V) ∧ ReaderB.Equiv E (ReaderB.slabR V)) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := congr_regions h1 h2
    exact ball_not_congr hV0 hV1 (single_ne_zero 1) (slabR_inv V 1 (by decide)) k hk
  have nt_s : ¬ (ReaderB.Equiv E (ReaderB.tubeR V) ∧ ReaderB.Equiv E (ReaderB.slabR V)) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := congr_regions h1 h2
    exact tube_not_congr_slab hV0 hV1 k hk
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · have hb : ReaderB.Equiv E (ReaderB.ballR V) := by
      rcases hc with ⟨-, hb⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
      · exact hb
      · exact absurd h2 (not_le.2 h)
      · exact absurd (pi_facts.1.trans h2) (not_le.2 h)
    exact ⟨hb, fun ht => nb_t ⟨hb, ht⟩, fun hs => nb_s ⟨hb, hs⟩⟩
  · have ht : ReaderB.Equiv E (ReaderB.tubeR V) := by
      rcases hc with ⟨h2, -⟩ | ⟨-, -, ht⟩ | ⟨h2, -⟩
      · exact absurd h2 (not_le.2 h)
      · exact ht
      · exact absurd h2 (not_le.2 h')
    exact ⟨ht, fun hb => nb_t ⟨hb, ht⟩, fun hs => nt_s ⟨ht, hs⟩⟩
  · have hs : ReaderB.Equiv E (ReaderB.slabR V) := by
      rcases hc with ⟨h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, hs⟩
      · exact absurd (h2.trans pi_facts.1) (not_le.2 h)
      · exact absurd h2 (not_le.2 h)
      · exact hs
    exact ⟨hs, fun hb => nb_s ⟨hb, hs⟩, fun ht => nt_s ⟨ht, hs⟩⟩

end

end CubicClosure

#print axioms CubicClosure.isTorusIso_iff
#print axioms CubicClosure.closure_B_readingClassification
#print axioms CubicClosure.closure_B_readingListedAreMinimizers
#print axioms CubicClosure.closure_B_readingEndpoints
#print axioms CubicClosure.closure_B_readingComplementClassification
#print axioms CubicClosure.closure_B_readingNoFurther
