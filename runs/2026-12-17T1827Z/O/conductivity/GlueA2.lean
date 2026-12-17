import Closure.ConductivityGlueA

/-!
# O125, reader A: linearity of reader A's `H¹`, `H¹₀`, the energy, and the gluing theorem
(run 2026-12-17T1827Z). See `GlueA.lean` for the plan.
-/

namespace GlueA

open ReaderA MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

variable {n : ℕ}

/-! ## Test functions are closed under `+` and `-` -/

theorem test_add {U : Set (E n)} {f g : E n → ℝ} (hf : IsTestFn U f) (hg : IsTestFn U g) :
    IsTestFn U (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

theorem test_neg {U : Set (E n)} {f : E n → ℝ} (hf : IsTestFn U f) : IsTestFn U (-f) :=
  ⟨hf.1.neg, hf.2.1.neg, (tsupport_neg f).symm ▸ hf.2.2⟩

theorem gradient_add_test {U : Set (E n)} {f g : E n → ℝ} (hf : IsTestFn U f)
    (hg : IsTestFn U g) : gradient (f + g) = gradient f + gradient g := by
  ext1 x
  simp only [gradient, Pi.add_apply]
  rw [fderiv_add ((hf.1.differentiable (by simp)) x) ((hg.1.differentiable (by simp)) x), map_add]

theorem gradient_neg_fn (f : E n → ℝ) : gradient (-f) = -gradient f := by
  ext1 x
  simp only [gradient, Pi.neg_apply]
  rw [fderiv_neg, map_neg]

/-! ## `H¹` and `H¹₀` are closed under `+`, `-` -/

theorem isWeakGrad_add {U : Set (E n)} {u w : E n → ℝ} {G H : E n → E n} (hu : IsH1 U u G)
    (hw : IsH1 U w H) : IsWeakGrad U (fun x => u x + w x) (fun x => G x + H x) := by
  intro φ hφ v
  have i1 := integrable_mul_of_memLp hu.1 (memLp_fderiv_test hφ v (volume.restrict U))
  have i2 := integrable_mul_of_memLp hw.1 (memLp_fderiv_test hφ v (volume.restrict U))
  have i3 := integrable_mul_of_memLp (hu.2.1.inner_const v) (memLp_test hφ (volume.restrict U))
  have i4 := integrable_mul_of_memLp (hw.2.1.inner_const v) (memLp_test hφ (volume.restrict U))
  simp_rw [add_mul, inner_add_left, add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, hu.2.2 φ hφ v, hw.2.2 φ hφ v, neg_add]

theorem isWeakGrad_neg {U : Set (E n)} {u : E n → ℝ} {G : E n → E n} (hu : IsH1 U u G) :
    IsWeakGrad U (fun x => -u x) (fun x => -G x) := by
  intro φ hφ v
  simp_rw [neg_mul, inner_neg_left, neg_mul, integral_neg, hu.2.2 φ hφ v]

theorem isH1_add {U : Set (E n)} {u w : E n → ℝ} {G H : E n → E n} (hu : IsH1 U u G)
    (hw : IsH1 U w H) : IsH1 U (fun x => u x + w x) (fun x => G x + H x) :=
  ⟨hu.1.add hw.1, hu.2.1.add hw.2.1, isWeakGrad_add hu hw⟩

theorem isH1_neg {U : Set (E n)} {u : E n → ℝ} {G : E n → E n} (hu : IsH1 U u G) :
    IsH1 U (fun x => -u x) (fun x => -G x) :=
  ⟨hu.1.neg, hu.2.1.neg, isWeakGrad_neg hu⟩

theorem tendsto_eLpNorm_add {μ : Measure (E n)} {F : Type*} [NormedAddCommGroup F]
    {a b : ℕ → E n → F} (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hb : ∀ k, AEStronglyMeasurable (b k) μ)
    (h1 : Tendsto (fun k => eLpNorm (a k) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun k => eLpNorm (b k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (a k + b k) 2 μ) atTop (𝓝 0) := by
  have h := h1.add h2
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun k => eLpNorm_add_le (by norm_num))

theorem isH10_add {U : Set (E n)} {u w : E n → ℝ} {G H : E n → E n} (hu : IsH10 U u G)
    (hw : IsH10 U w H) : IsH10 U (fun x => u x + w x) (fun x => G x + H x) := by
  obtain ⟨hu1, φ, hφ, h1, h2⟩ := hu
  obtain ⟨hw1, ψ, hψ, h3, h4⟩ := hw
  refine ⟨isH1_add hu1 hw1, fun k => φ k + ψ k, fun k => test_add (hφ k) (hψ k), ?_, ?_⟩
  · have e : ∀ k, (φ k + ψ k) - (fun x => u x + w x) = (φ k - u) + (ψ k - w) := by
      intro k; ext x; simp; ring
    simp_rw [e]
    exact tendsto_eLpNorm_add
      (fun k => ((memLp_test (hφ k) _).sub hu1.1).aestronglyMeasurable)
      (fun k => ((memLp_test (hψ k) _).sub hw1.1).aestronglyMeasurable) h1 h3
  · have e : ∀ k, gradient (φ k + ψ k) - (fun x => G x + H x) =
        (gradient (φ k) - G) + (gradient (ψ k) - H) := by
      intro k; rw [gradient_add_test (hφ k) (hψ k)]; ext x; simp; abel
    simp_rw [e]
    exact tendsto_eLpNorm_add
      (fun k => ((memLp_gradient_test (hφ k) _).sub hu1.2.1).aestronglyMeasurable)
      (fun k => ((memLp_gradient_test (hψ k) _).sub hw1.2.1).aestronglyMeasurable) h2 h4

theorem isH10_neg {U : Set (E n)} {u : E n → ℝ} {G : E n → E n} (hu : IsH10 U u G) :
    IsH10 U (fun x => -u x) (fun x => -G x) := by
  obtain ⟨hu1, φ, hφ, h1, h2⟩ := hu
  refine ⟨isH1_neg hu1, fun k => -φ k, fun k => test_neg (hφ k), ?_, ?_⟩
  · have e : ∀ k, (-φ k) - (fun x => -u x) = -(φ k - u) := by
      intro k; ext x; simp; ring
    simp_rw [e, eLpNorm_neg]; exact h1
  · have e : ∀ k, gradient (-φ k) - (fun x => -G x) = -(gradient (φ k) - G) := by
      intro k; rw [gradient_neg_fn]; ext x; simp; abel
    simp_rw [e, eLpNorm_neg]; exact h2

theorem isH10_zero (U : Set (E n)) : IsH10 U (fun _ => (0 : ℝ)) (fun _ => (0 : E n)) := by
  have ht : IsTestFn U (fun _ => (0 : ℝ)) :=
    ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  refine ⟨⟨MemLp.zero', MemLp.zero', fun φ _ v => by simp⟩, fun _ => fun _ => 0, fun _ => ht,
    ?_, ?_⟩
  · simp
  · have : gradient (fun _ : E n => (0 : ℝ)) = 0 := by ext1 x; simp [gradient]
    simp [this]

theorem isH10_congr {U : Set (E n)} {u u' : E n → ℝ} {G G' : E n → E n} (h : IsH10 U u G)
    (hu : u = u') (hG : G = G') : IsH10 U u' G' := hu ▸ hG ▸ h

/-! ## The energy -/

theorem integrable_energy {U : Set (E n)} {c C : ℝ} {γ : E n → ℝ} (hγ : IsConductivity U c C γ)
    {G H : E n → E n} (hG : MemLp G 2 (volume.restrict U)) (hH : MemLp H 2 (volume.restrict U)) :
    Integrable (fun x => γ x * inner ℝ (G x) (H x)) (volume.restrict U) := by
  refine (integrable_inner_of_memLp hG hH).bdd_mul (c := max |c| |C|) hγ.1 ?_
  filter_upwards [hγ.2] with x hx
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := neg_abs_le c; have := le_max_left |c| |C|; linarith [hx.1]
  · have := le_abs_self C; have := le_max_right |c| |C|; linarith [hx.2]

theorem energy_sub_left {U : Set (E n)} {c C : ℝ} {γ : E n → ℝ} (hγ : IsConductivity U c C γ)
    {G G' H : E n → E n} (hG : MemLp G 2 (volume.restrict U))
    (hG' : MemLp G' 2 (volume.restrict U)) (hH : MemLp H 2 (volume.restrict U)) :
    energy U γ (fun x => G x - G' x) H = energy U γ G H - energy U γ G' H := by
  unfold energy
  rw [← integral_sub (integrable_energy hγ hG hH) (integrable_energy hγ hG' hH)]
  congr 1; ext x; rw [inner_sub_left]; ring

end GlueA
