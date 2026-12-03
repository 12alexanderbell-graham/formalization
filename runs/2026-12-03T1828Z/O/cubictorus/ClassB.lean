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

end

end CubicClosure

#print axioms CubicClosure.isTorusIso_iff
#print axioms CubicClosure.closure_B_readingClassification
#print axioms CubicClosure.closure_B_readingListedAreMinimizers
#print axioms CubicClosure.closure_B_readingEndpoints
#print axioms CubicClosure.closure_B_readingComplementClassification
