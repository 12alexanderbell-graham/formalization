import Readings.trihilbert

/-! # Target O, family O90: the Finite truncations lemma, independence of representatives (run 2026-12-10T0228Z).

Row O90 recorded "independence of representatives" as not closed (no frozen statement; the release has no such
lemma). It needs only Mathlib: if `F = F'` a.e. on `ℝ²`, the set of `(z, t)` with `F(z + (t, 0)) ≠ F'(z + (t, 0))`
lies in the preimage of a measurable null set `N`, whose `t`-sections are translates of `N`, hence null; by Tonelli
it is null in `ℝ² × ℝ`, so for almost every `z` the slices agree for almost every `t`, and every truncation
integral (any region, any kernel) is the same for `(F, G)` and `(F', G')` off one null set of `z`. Proved here for
readers A, B, C from their definitions alone; no frozen statement is used. -/

open MeasureTheory

namespace TargetO.TriHilbertRep

/-- Off a measurable null set `N` of the plane, almost every point's translates `z + v t` avoid `N` for a.e. `t`. -/
theorem slice_ae {N : Set (ℝ × ℝ)} (hNm : MeasurableSet N) (hN0 : volume N = 0) (v : ℝ → ℝ × ℝ)
    (hv : Measurable v) : ∀ᵐ z : ℝ × ℝ, ∀ᵐ t : ℝ, z + v t ∉ N := by
  have hm : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1 + v p.2 ∈ N} :=
    hNm.preimage (measurable_fst.add (hv.comp measurable_snd))
  have h0 : ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) {p | p.1 + v p.2 ∈ N} = 0 := by
    rw [Measure.prod_apply_symm hm]
    have : ∀ t : ℝ, (volume : Measure (ℝ × ℝ)) ((fun z => (z, t)) ⁻¹' {p : (ℝ × ℝ) × ℝ | p.1 + v p.2 ∈ N}) = 0 := by
      intro t
      show volume ((fun z => z + v t) ⁻¹' N) = 0
      rw [measure_preimage_add_right]; exact hN0
    exact (lintegral_congr this).trans lintegral_zero
  have hae : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)), p.1 + v p.2 ∉ N :=
    measure_eq_zero_iff_ae_notMem.1 h0
  exact Measure.ae_ae_of_ae_prod hae

/-- Slices along `t ↦ z + v t` of a.e.-equal functions agree a.e., for almost every `z`. -/
theorem slice_eq {F F' : ℝ × ℝ → ℂ} (h : F =ᵐ[volume] F') (v : ℝ → ℝ × ℝ) (hv : Measurable v) :
    ∀ᵐ z : ℝ × ℝ, ∀ᵐ t : ℝ, F (z + v t) = F' (z + v t) := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  filter_upwards [slice_ae hNm hN0 v hv] with z hz
  filter_upwards [hz] with t ht
  by_contra hne
  exact ht (hsub hne)

/-- Every truncation-type integral is the same for `(F, G)` and `(F', G')`, off one null set of points. -/
theorem rep_core {F G F' G' : ℝ × ℝ → ℂ} (hF : F =ᵐ[volume] F') (hG : G =ᵐ[volume] G')
    (φ : ℂ → ℂ → ℝ → ℂ) :
    ∀ᵐ z : ℝ × ℝ, ∀ s : Set ℝ,
      ∫ t in s, φ (F (z.1 + t, z.2)) (G (z.1, z.2 + t)) t =
        ∫ t in s, φ (F' (z.1 + t, z.2)) (G' (z.1, z.2 + t)) t := by
  filter_upwards [slice_eq hF (fun t => (t, 0)) (by fun_prop),
    slice_eq hG (fun t => (0, t)) (by fun_prop)] with z h1 h2
  intro s
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h1, h2] with t e1 e2
  have p1 : z + (t, (0 : ℝ)) = (z.1 + t, z.2) := Prod.ext rfl (add_zero _)
  have p2 : z + ((0 : ℝ), t) = (z.1, z.2 + t) := Prod.ext (add_zero _) rfl
  rw [p1] at e1; rw [p2] at e2
  rw [e1, e2]

theorem null_set {P : ℝ × ℝ → Prop} (h : ∀ᵐ z : ℝ × ℝ, P z) :
    ∃ N : Set (ℝ × ℝ), volume N = 0 ∧ ∀ z, z ∉ N → P z :=
  ⟨{z | ¬ P z}, ae_iff.1 h, fun z hz => not_not.1 hz⟩

theorem closure_A_rep : type_of% @ReaderA.reading_finite_truncations_representatives := by
  intro F G F' G' _ _ hF hG
  filter_upwards [rep_core hF hG (fun a b t => a * b / (t : ℂ))] with q hq
  intro ε R _ _
  exact hq _

theorem closure_B_rep : type_of% @ReaderB.readingFiniteTruncationsRep := by
  intro F G F' G' _ _ hF hG
  filter_upwards [rep_core hF hG (fun a b t => a * b / (t : ℂ))] with q hq
  intro ε R _ _
  exact hq _

theorem closure_C_rep : type_of% @ReaderC.reading_trihilbert_finite_trunc_b := by
  intro F G F' G' _ _ hF hG
  obtain ⟨N, hN, h⟩ := null_set (rep_core hF hG (fun a b t => a * b * ((t⁻¹ : ℝ) : ℂ)))
  exact ⟨N, hN, fun p hp ε R _ _ => h p hp _⟩

end TargetO.TriHilbertRep

#print axioms TargetO.TriHilbertRep.closure_A_rep
#print axioms TargetO.TriHilbertRep.closure_B_rep
#print axioms TargetO.TriHilbertRep.closure_C_rep
