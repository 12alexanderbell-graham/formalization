import Closure.ConductivityExistB2
import Readings.conductivity

/-!
# O125, reader B: reader B's notions are reader A's (run 2026-12-18T0627Z)

Reader B's `IsTest`, `IsH1`, `IsAdmissible` are reader A's `IsTestFn`, `IsH1`, `0 < c ∧ c < C ∧ IsConductivity`
by definition; reader B's `IsH10` (integrals of squares tend to `0`) is reader A's (`eLpNorm`s tend to `0`), so
reader B's weak solutions and `SameDN` are reader A's weak solutions and `SameDtoN`, on any set `Ω`.
Also: `SameDtoN` is unchanged by changing the conductivities on null sets, and `OneNearBoundary` with the
bounds gives `c ≤ 1 ≤ C`.
-/

namespace CorB

open MeasureTheory Filter Topology Set GlueA
open scoped ContDiff ENNReal

/-- For nonnegative real sequences, `t → 0` iff `t² → 0`. -/
theorem tendsto_zero_iff_sq {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) :
    Tendsto t atTop (𝓝 0) ↔ Tendsto (fun k => t k ^ 2) atTop (𝓝 0) := by
  constructor
  · intro h; simpa using h.pow 2
  · intro h
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h
    simp only [Real.sqrt_zero] at h2
    refine h2.congr fun k => ?_
    simp [Function.comp, Real.sqrt_sq (ht k)]

theorem tendsto_eLpNorm_iff {F : Type*} [NormedAddCommGroup F] {μ : Measure (ReaderA.E 3)}
    {f : ℕ → ReaderA.E 3 → F} (hf : ∀ k, MemLp (f k) 2 μ) :
    Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0) ↔
      Tendsto (fun k => ∫ x, ‖f k x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have e : ∀ k, ∫ x, ‖f k x‖ ^ 2 ∂μ = (eLpNorm (f k) 2 μ).toReal ^ 2 := fun k =>
    (ExistB.toReal_eLpNorm_sq (hf k)).symm
  simp_rw [e]
  rw [← tendsto_zero_iff_sq (fun k => ENNReal.toReal_nonneg), ← ENNReal.toReal_zero,
    ENNReal.tendsto_toReal_iff (fun k => (hf k).eLpNorm_ne_top) ENNReal.zero_ne_top]

variable {Ω : Set (ReaderA.E 3)}

theorem isH10_iff {u : ReaderA.E 3 → ℝ} {g : ReaderA.E 3 → ReaderA.E 3} :
    ReaderB.IsH10 Ω u g ↔ ReaderA.IsH10 Ω u g := by
  constructor
  · rintro ⟨h1, φ, hφ, t1, t2⟩
    have hA : ReaderA.IsH1 Ω u g := h1
    refine ⟨hA, φ, hφ, ?_, ?_⟩
    · rw [tendsto_eLpNorm_iff (fun k => (memLp_test (hφ k) _).sub hA.1)]
      refine t1.congr fun k => ?_
      congr 1; ext x; simp [Real.norm_eq_abs, sq_abs]
    · rw [tendsto_eLpNorm_iff (fun k => (memLp_gradient_test (hφ k) _).sub hA.2.1)]
      exact t2
  · rintro ⟨hA, φ, hφ, t1, t2⟩
    refine ⟨hA, φ, hφ, ?_, ?_⟩
    · rw [tendsto_eLpNorm_iff (fun k => (memLp_test (hφ k) _).sub hA.1)] at t1
      refine t1.congr fun k => ?_
      congr 1; ext x; simp [Real.norm_eq_abs, sq_abs]
    · rw [tendsto_eLpNorm_iff (fun k => (memLp_gradient_test (hφ k) _).sub hA.2.1)] at t2
      exact t2

theorem isWeakSolution_iff {γ : ReaderA.E 3 → ℝ} {u : ReaderA.E 3 → ℝ}
    {g : ReaderA.E 3 → ReaderA.E 3} :
    ReaderB.IsWeakSolution Ω γ u g ↔ ReaderA.IsWeakSolution Ω γ u g := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ Gφ hφ => h2 φ Gφ (isH10_iff.2 hφ)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun φ Gφ hφ => h2 φ Gφ (isH10_iff.1 hφ)⟩

theorem sameDN_iff {γ₀ γ₁ : ReaderA.E 3 → ℝ} :
    ReaderB.SameDN Ω γ₀ γ₁ ↔ ReaderA.SameDtoN Ω γ₀ γ₁ := by
  constructor
  · intro h u₀ G₀ u₁ G₁ hs₀ hs₁ hd v Gv hv
    exact h u₀ u₁ v G₀ G₁ Gv (isWeakSolution_iff.2 hs₀) (isWeakSolution_iff.2 hs₁)
      (isH10_iff.2 hd) hv
  · intro h u₀ u₁ v g₀ g₁ gv hs₀ hs₁ hd hv
    exact h u₀ g₀ u₁ g₁ (isWeakSolution_iff.1 hs₀) (isWeakSolution_iff.1 hs₁)
      (isH10_iff.1 hd) v gv hv

theorem energy_congr_ae {γ δ : ReaderA.E 3 → ℝ} (h : γ =ᵐ[volume.restrict Ω] δ)
    (G H : ReaderA.E 3 → ReaderA.E 3) : ReaderA.energy Ω γ G H = ReaderA.energy Ω δ G H := by
  unfold ReaderA.energy
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

theorem sameDtoN_congr_ae {γ₀ γ₁ δ₀ δ₁ : ReaderA.E 3 → ℝ}
    (h₀ : γ₀ =ᵐ[volume.restrict Ω] δ₀) (h₁ : γ₁ =ᵐ[volume.restrict Ω] δ₁)
    (h : ReaderA.SameDtoN Ω γ₀ γ₁) : ReaderA.SameDtoN Ω δ₀ δ₁ := by
  intro u₀ G₀ u₁ G₁ hs₀ hs₁ hd v Gv hv
  have hs₀' : ReaderA.IsWeakSolution Ω γ₀ u₀ G₀ :=
    ⟨hs₀.1, fun φ Gφ hφ => by rw [energy_congr_ae h₀]; exact hs₀.2 φ Gφ hφ⟩
  have hs₁' : ReaderA.IsWeakSolution Ω γ₁ u₁ G₁ :=
    ⟨hs₁.1, fun φ Gφ hφ => by rw [energy_congr_ae h₁]; exact hs₁.2 φ Gφ hφ⟩
  rw [← energy_congr_ae h₀, ← energy_congr_ae h₁]
  exact h u₀ G₀ u₁ G₁ hs₀' hs₁' hd v Gv hv

/-- `γ = 1` near the boundary of `B(0,3)` and `c ≤ γ ≤ C` a.e. give `c ≤ 1 ≤ C`. -/
theorem c_le_one_le_C {γ : ReaderA.E 3 → ℝ} {c C : ℝ}
    (hb : ∀ᵐ x ∂(volume.restrict ReaderB.ball3), c ≤ γ x ∧ γ x ≤ C)
    (hone : ReaderB.OneNearBoundary ReaderB.ball3 γ) : c ≤ 1 ∧ 1 ≤ C := by
  obtain ⟨U, hU, hfU, h1⟩ := hone
  obtain ⟨p, hp⟩ := exists_norm_eq (ReaderA.E 3) (show (0 : ℝ) ≤ 3 by norm_num)
  have hpf : p ∈ frontier ReaderB.ball3 := by
    rw [ReaderB.ball3, frontier_ball _ (by norm_num : (3 : ℝ) ≠ 0), mem_sphere_zero_iff_norm]
    exact hp
  have hne : (U ∩ ReaderB.ball3).Nonempty :=
    mem_closure_iff_nhds.1 (frontier_subset_closure hpf) U (hU.mem_nhds (hfU hpf))
  have hpos : volume (ReaderB.ball3 ∩ U) ≠ 0 := by
    rw [inter_comm]
    exact (hU.inter Metric.isOpen_ball).measure_ne_zero volume hne
  have hb' : ∀ᵐ x ∂(volume.restrict (ReaderB.ball3 ∩ U)), c ≤ γ x ∧ γ x ≤ C :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hb
  haveI : (ae (volume.restrict (ReaderB.ball3 ∩ U))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]; exact hpos
  obtain ⟨x, hx1, hx2⟩ := (h1.and hb').exists
  rw [hx1] at hx2
  exact hx2

end CorB
