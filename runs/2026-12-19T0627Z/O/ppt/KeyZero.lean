import OAI.Analysis.Quantum.DimensionTen.Channel

/-! # Target O, family O113 (PPT maps on M₁₀; "Entanglement with zero distillable secret key in local dimension ten"):
the title claim K_D(ρ) = 0 for the dimension-ten state, composed from OpenAI's own library (run 2026-12-19T0627Z).

Filed since run 2026-12-02T1628Z as "disclosed (docs/272.md: the zero-distillable-secret-key statement is outside the
selected challenges); no reader formalized K_D". Library search of the O-dimtenchannel build (run 50108226397, 7,629
declarations) this run: the release's library defines the secret-key model (`OAI.ZeroKey.distillableSecretKey`,
modules `OAI.InformationTheory.SecretKey.*`) and proves, with standard axioms,

* `OAI.ZeroKey.class_distillableSecretKey_zero` (and `class_uniformProtocolGap`, `class_uniformCompletedGap`): every
  density `R = (L ⊗ M)(|χ⟩⟨χ|)` with `L`, `M` PPT (`InClass`) has `K_D(R) = 0` and the 1/5 error gaps;
* `OAI.DimensionTen.compositeChoi_transfer` (`OAI.InformationTheory.DimensionTen.ChoiTransfer`): the frozen
  `Z = choi (phiTwo ∘ phiOne)` equals `(phiOneSharp ⊗ phiTwoLinear)(|ω⟩⟨ω|)`, both maps PPT.

No declaration of the release combines them: the only `MainClaim` in the library (`OAI.ZeroKey.Explicit.main`) is
about a different explicit state, `rhoFin`, of local dimension `m = Q·D` with `Q = C(1027,513)³` and
`D = 4^C(Q,8)` (`m_eq`, `D_eq`, `b`), not the ten-dimensional `ρ = Z / tr Z` of the title and of Theorem
main-state. This file composes them: `tenState_mainClaim` is Theorem main-state for `ρ = Z / tr Z` on
`ℂ¹⁰ ⊗ ℂ¹⁰`, stated with OpenAI's definitions (density, separability, `distillableSecretKey`, the two gaps).

What this does NOT check: that OpenAI's `distillableSecretKey`, `UniformProtocolGap` and `UniformCompletedGap` say
what Definitions def:protocol and def:distillable-key of the manuscript say (no blind reading exists; the
definitions lie beyond the excerpt `runs/2026-12-02T1628Z/O/ppt/sources/ppt.tex`). -/

namespace TargetO.PPTKey

open OAI.DimensionTen OAI.ZeroKey ComplexOrder

/-- The frozen `Z` of `main_pair`, as the library names it. -/
theorem compositeChoi_def : compositeChoi = choi (phiTwo ∘ phiOne) := rfl

/-- `tensorMap` is linear in its input matrix. -/
theorem tensorMap_smul {a b c d : ℕ} (L : OAI.ZeroKey.Mat a →ₗ[ℂ] OAI.ZeroKey.Mat b)
    (M : OAI.ZeroKey.Mat c →ₗ[ℂ] OAI.ZeroKey.Mat d) (k : ℂ) (U : Matrix (Fin a × Fin c) (Fin a × Fin c) ℂ) :
    OAI.ZeroKey.tensorMap L M (k • U) = k • OAI.ZeroKey.tensorMap L M U := by
  ext i j
  simp only [OAI.ZeroKey.tensorMap, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `outer (s • χ) (s • χ) = s² • outer χ χ` for real `s`. -/
theorem outer_smul_real {ι : Type} (s : ℝ) (χ : ι → ℂ) :
    outer ((s : ℂ) • χ) ((s : ℂ) • χ) = ((s ^ 2 : ℝ) : ℂ) • outer χ χ := by
  ext i j
  simp only [outer, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_apply]
  push_cast; ring

/-- The trace of the frozen `Z`, a positive real. -/
noncomputable def t : ℝ := (compositeChoi.trace).re

theorem trace_eq : compositeChoi.trace = (t : ℂ) := by
  have h := compositeChoi_posSemidef.trace_nonneg
  have him : (compositeChoi.trace).im = 0 := ((Complex.nonneg_iff).1 h).2.symm
  exact Complex.ext rfl (by simp [t, him])

theorem t_pos : 0 < t := by
  have h0 : 0 ≤ compositeChoi.trace := compositeChoi_posSemidef.trace_nonneg
  have hne : compositeChoi.trace ≠ 0 := fun h =>
    compositeChoi_ne ((compositeChoi_posSemidef.trace_eq_zero_iff).1 h)
  rw [trace_eq] at h0 hne
  have h0' : 0 ≤ t := Complex.zero_le_real.1 h0
  have hne' : t ≠ 0 := fun h => hne (by rw [h]; simp)
  exact lt_of_le_of_ne h0' (Ne.symm hne')

/-- The state of Theorem main-state: `ρ = Z / tr Z` on `ℂ¹⁰ ⊗ ℂ¹⁰`. -/
noncomputable def ρ : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ := ((t⁻¹ : ℝ) : ℂ) • compositeChoi

theorem ρ_density : OAI.ZeroKey.Density ρ := by
  refine ⟨?_, ?_⟩
  · exact compositeChoi_posSemidef.smul (Complex.zero_le_real.2 (inv_nonneg.2 t_pos.le))
  · rw [ρ, Matrix.trace_smul, trace_eq, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ t_pos.ne',
      Complex.ofReal_one]

theorem ρ_inClass : InClass ρ := by
  refine ⟨ρ_density, 10, 10, phiOneSharp, phiTwoLinear, ((Real.sqrt t)⁻¹ : ℝ) • omega 10,
    phiOneSharp_pptType, phiTwo_pptType, ?_⟩
  rw [show (((Real.sqrt t)⁻¹ : ℝ) • omega 10 : Fin 10 × Fin 10 → ℂ) = (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • omega 10
    from rfl, outer_smul_real, tensorMap_smul, compositeChoi_transfer, ρ, inv_pow,
    Real.sq_sqrt t_pos.le]

theorem ρ_not_separable : ¬ OAI.ZeroKey.Separable ρ := by
  rintro ⟨n, A, B, hA, hB, h⟩
  apply compositeChoi_not_separable
  refine ⟨n, fun s => ((t : ℝ) : ℂ) • A s, B, fun s => ⟨(hA s).smul (Complex.zero_le_real.2 t_pos.le), hB s⟩, ?_⟩
  have hZ : compositeChoi = ((t : ℝ) : ℂ) • ρ := by
    rw [ρ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ t_pos.ne', Complex.ofReal_one, one_smul]
  rw [hZ, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ext i j
  simp [Matrix.kroneckerMap_apply, Matrix.kronecker, mul_assoc]

theorem ρ_productfree (u v : Fin 10 → ℂ) (w : Fin 10 × Fin 10 → ℂ) (h : ρ.mulVec w = productVector u v) :
    u = 0 ∨ v = 0 := by
  apply compositeChoi_productfree u v ((((t⁻¹ : ℝ) : ℂ)) • w)
  rw [Matrix.mulVec_smul, ← h, ρ, Matrix.smul_mulVec]

/-- **Theorem main-state of the manuscript for the dimension-ten state, with OpenAI's definitions**: `ρ = Z / tr Z`
(`Z` the frozen `choi (phiTwo ∘ phiOne)`) is a density operator on `ℂ¹⁰ ⊗ ℂ¹⁰`, not separable, with no nonzero
product vector in its range, with distillable secret key `0`, and with the uniform `1/5` gaps for bit-output
protocols and completed key trials. -/
theorem tenState_mainClaim :
    ∃ hρ : OAI.ZeroKey.Density ρ, ¬ OAI.ZeroKey.Separable ρ ∧
      (∀ (u v : Fin 10 → ℂ) (w : Fin 10 × Fin 10 → ℂ), ρ.mulVec w = productVector u v → u = 0 ∨ v = 0) ∧
      distillableSecretKey ρ hρ = 0 ∧ UniformProtocolGap ρ hρ ∧ UniformCompletedGap ρ hρ :=
  ⟨ρ_density, ρ_not_separable, ρ_productfree,
    class_distillableSecretKey_zero ρ ρ_density ρ_inClass,
    class_uniformProtocolGap ρ ρ_density ρ_inClass,
    class_uniformCompletedGap ρ ρ_density ρ_inClass⟩

/-- The same state is the frozen `Z` normalized: `ρ = (tr Z)⁻¹ • Z`. -/
theorem ρ_eq : ρ = (compositeChoi.trace)⁻¹ • choi (phiTwo ∘ phiOne) := by
  rw [ρ, trace_eq, compositeChoi_def, Complex.ofReal_inv]

end TargetO.PPTKey

#print axioms TargetO.PPTKey.tenState_mainClaim
#print axioms TargetO.PPTKey.ρ_eq
