import Mathlib
import ComparatorChallenges.Heisenberg

/-!
# O157 fidelity probe: what the frozen KMS condition says about temperature

Run 2026-12-09T1028Z (auditor, 48.4). OpenAI's frozen `OAI.Heisenberg.IsKMS β ω` asks, for all `A B`,
for a bounded function `F`, continuous on the closed strip `0 ≤ Im z ≤ β` and holomorphic inside, with
`F t = ω (A * τ_t B)` and `F (t + iβ) = ω (τ_t B * A)`. The three blind readers copied that order from the
paper's definition, so their closures cannot tell whether the order (together with `τ_t = e^{itH}·e^{-itH}` and
`H = -∑ S·S`) describes the ferromagnet at temperature `1/β` or at `-1/β` (the antiferromagnet's sign).

This file proves, for the frozen condition itself:

* `detailed_balance`: if `τ_t B = e^{itE} B` for every `t` (`B` raises the energy by `E`), then
  `ω (A * B) = e^{βE} ω (B * A)` for every `A`.
* `boltzmann`: with `A = B⋆`, `ω (B * B⋆) = e^{-βE} ω (B⋆ * B)`: the level reached by `B` (higher by `E`)
  is occupied `e^{-βE}` times the level it starts from. That is the Gibbs weight `e^{-βH}` at positive
  temperature `1/β` of the `H` in the dynamics. The other order of the two boundary values would give `e^{+βE}`
  (`detailed_balance_swapped`, proved too, so the sign is a theorem, not a reading).
* `frozen_detailed_balance`, `frozen_boltzmann`: the same for `OAI.Heisenberg.IsKMS β ω` with the frozen
  `dynamics d ℓ`, through `isKMS_iff` (`Iff.rfl`).
* `heisenbergEvolution_eigen`: in any complete normed algebra, if `H * B - B * H = E • B` then
  `e^{itH} B e^{-itH} = e^{itE} B`, which is the frozen `finiteDynamics` shape; so `B` with `[H, B] = E B` is an
  energy raiser for the frozen finite-volume dynamics, in the sense used above.

The proof of `detailed_balance`: `G z = F z · e^{-izE}` is bounded and holomorphic on the strip and equal to the
constants `ω(AB)` on `Im z = 0` and `e^{βE} ω(BA)` on `Im z = β`; Phragmén–Lindelöf on the strip makes `G`
invariant under real translations, so its derivative vanishes, `G` is constant inside, and by continuity the two
boundary constants agree.
-/

open Complex Set Filter Topology

namespace AuditKMS

/-- The body of the frozen `OAI.Heisenberg.IsKMS`, character for character, with the dynamics `τ` and the
functional `φ` as parameters. -/
def KMSFor {𝔄 : Type*} [Mul 𝔄] (τ : ℝ → 𝔄 → 𝔄) (φ : 𝔄 → ℂ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ A B : 𝔄, ∃ F : ℂ → ℂ,
    ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β} ∧
    DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β} ∧
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ C) ∧
    (∀ t : ℝ, F t = φ (A * τ t B)) ∧
    (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = φ (τ t B * A))

/-- The same with the two boundary values exchanged (the other convention). -/
def KMSForSwapped {𝔄 : Type*} [Mul 𝔄] (τ : ℝ → 𝔄 → 𝔄) (φ : 𝔄 → ℂ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ A B : 𝔄, ∃ F : ℂ → ℂ,
    ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β} ∧
    DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β} ∧
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ C) ∧
    (∀ t : ℝ, F t = φ (τ t B * A)) ∧
    (∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = φ (A * τ t B))

theorem isKMS_iff {d ℓ : ℕ} (β : ℝ) (ω : OAI.Heisenberg.State d ℓ) :
    OAI.Heisenberg.IsKMS β ω ↔ KMSFor (OAI.Heisenberg.dynamics d ℓ) ω.functional β := Iff.rfl

/-- A bounded function on the closed strip that is holomorphic inside and takes constant values on the
two boundary lines takes the same value on both. -/
theorem strip_const {β : ℝ} (hβ : 0 < β) (G : ℂ → ℂ)
    (hc : ContinuousOn G {z | 0 ≤ z.im ∧ z.im ≤ β})
    (hd : DifferentiableOn ℂ G {z | 0 < z.im ∧ z.im < β})
    (hb : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖G z‖ ≤ C)
    (c₁ c₂ : ℂ) (h₁ : ∀ t : ℝ, G t = c₁) (h₂ : ∀ t : ℝ, G ((t : ℂ) + Complex.I * β) = c₂) :
    c₁ = c₂ := by
  obtain ⟨C, hC⟩ := hb
  set U : Set ℂ := im ⁻¹' Ioo 0 β with hU
  set K : Set ℂ := im ⁻¹' Icc 0 β with hK
  have hUeq : U = {z | 0 < z.im ∧ z.im < β} := rfl
  have hKeq : K = {z | 0 ≤ z.im ∧ z.im ≤ β} := rfl
  have hclos : closure U = K := by
    rw [hU, Complex.closure_preimage_im, closure_Ioo hβ.ne]
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_im
  -- boundary lines: any `z` with `im z = 0` is `↑(re z)`, with `im z = β` is `↑(re z) + I β`
  have line0 : ∀ z : ℂ, z.im = 0 → G z = c₁ := by
    intro z hz
    have : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [this]; exact h₁ _
  have lineβ : ∀ z : ℂ, z.im = β → G z = c₂ := by
    intro z hz
    have : z = ((z.re : ℝ) : ℂ) + Complex.I * β := by apply Complex.ext <;> simp [hz]
    rw [this]; exact h₂ _
  -- growth hypothesis of Phragmén–Lindelöf for a function bounded on `K`
  have growth : ∀ H : ℂ → ℂ, (∀ z ∈ K, ‖H z‖ ≤ 2 * C) →
      ∃ c < Real.pi / (β - 0), ∃ B, H =O[comap (_root_.abs ∘ re) atTop ⊓ 𝓟 U]
        fun z ↦ Real.exp (B * Real.exp (c * |z.re|)) := by
    intro H hH
    refine ⟨0, by have := Real.pi_pos; positivity, 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun z hz => ?_)
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hH z (Ioo_subset_Icc_self hz)
  -- translation invariance
  have hdc : DiffContOnCl ℂ G U := ⟨hd, by rw [hclos]; exact hc⟩
  have transl : ∀ s : ℝ, ∀ z ∈ K, G (z + s) = G z := by
    intro s
    have hshift : DiffContOnCl ℂ (fun z => G (z + s)) U := by
      refine ⟨?_, ?_⟩
      · intro z hz
        have hz' : z + s ∈ U := by simpa [hU] using hz
        exact ((hd.differentiableAt (hUo.mem_nhds hz')).comp z
          (differentiableAt_id.add_const _)).differentiableWithinAt
      · rw [hclos]
        refine hc.comp (continuous_id.add continuous_const).continuousOn ?_
        intro z hz; simpa [hKeq] using hz
    have := PhragmenLindelof.eqOn_horizontal_strip hshift
      (growth _ (fun z hz => by
        have hz' : z + s ∈ K := by simpa [hK] using hz
        exact (hC _ hz'.1 hz'.2).trans (by linarith [norm_nonneg (G 0), (hC 0 (by simp) (by simp [hβ.le]))])))
      hdc (growth _ (fun z hz => (hC _ hz.1 hz.2).trans (by
        linarith [norm_nonneg (G 0), (hC 0 (by simp) (by simp [hβ.le]))])))
      (fun z hz => by rw [line0 _ (by simpa using hz), line0 _ hz])
      (fun z hz => by rw [lineβ _ (by simpa using hz), lineβ _ hz])
    exact this
  -- derivative zero inside
  have hder : U.EqOn (deriv G) 0 := by
    intro z hz
    have hGz : HasDerivAt G (deriv G z) z :=
      (hd.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun w : ℂ => G (z + w)) (deriv G z) ((0 : ℝ) : ℂ) := by
      exact HasDerivAt.comp_const_add z _ (by simpa using hGz)
    have h2 : HasDerivAt (fun s : ℝ => G (z + s)) (deriv G z) 0 := h1.comp_ofReal
    have h3 : (fun s : ℝ => G (z + s)) = fun _ => G z := by
      funext s; rw [add_comm]; simpa [add_comm] using transl s z (Ioo_subset_Icc_self hz)
    rw [h3] at h2
    exact (h2.unique (hasDerivAt_const _ _)).trans rfl
  -- constant inside, hence on the closed strip
  have hconv : Convex ℝ U := by
    have : U = {z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < β} := by ext z; simp [hU]
    rw [this]
    exact (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_halfSpace_lt Complex.imLm.isLinear β)
  have hmid : Complex.I * ((β / 2 : ℝ) : ℂ) ∈ U := by
    simp only [hU, mem_preimage, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add,
      mem_Ioo]
    constructor <;> linarith
  have hconst : EqOn G (fun _ => G (Complex.I * ((β / 2 : ℝ) : ℂ))) U := fun z hz =>
    hUo.is_const_of_deriv_eq_zero hconv.isPreconnected hd hder hz hmid
  have hK' : EqOn G (fun _ => G (Complex.I * ((β / 2 : ℝ) : ℂ))) K :=
    hconst.of_subset_closure hc continuousOn_const (preimage_mono Ioo_subset_Icc_self) (by rw [hclos])
  have e1 : G 0 = c₁ := by simpa using h₁ 0
  have e2 : G (Complex.I * β) = c₂ := by simpa using h₂ 0
  rw [← e1, ← e2, hK' (show (0 : ℂ) ∈ K by simp [hK, hβ.le]),
    hK' (show Complex.I * (β : ℂ) ∈ K by simp [hK, hβ.le])]

/-- The analytic core: a bounded function on the strip, holomorphic inside, with boundary values
`F t = e^{itE} p` and `F (t + iβ) = e^{itE} q`, has `p = e^{βE} q`. -/
theorem balance_core {β : ℝ} (hβ : 0 < β) (E : ℝ) (F : ℂ → ℂ) (p q : ℂ)
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ β})
    (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < β})
    (hb : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖F z‖ ≤ C)
    (h0 : ∀ t : ℝ, F t = Complex.exp (Complex.I * t * E) * p)
    (h1 : ∀ t : ℝ, F ((t : ℂ) + Complex.I * β) = Complex.exp (Complex.I * t * E) * q) :
    p = (Real.exp (β * E) : ℂ) * q := by
  obtain ⟨C, hC⟩ := hb
  let w : ℂ → ℂ := fun z => Complex.exp (-(Complex.I * z * E))
  have hw : Continuous w := by fun_prop
  have hwd : Differentiable ℂ w := by fun_prop
  have hwn : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β → ‖w z‖ ≤ Real.exp (|E| * β) := by
    intro z h0 h1
    simp only [w, Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-(Complex.I * z * E)).re = z.im * E := by simp [mul_comm]
    rw [this]
    calc z.im * E ≤ |z.im * E| := le_abs_self _
      _ = |z.im| * |E| := abs_mul _ _
      _ ≤ β * |E| := by rw [abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |E| * β := mul_comm _ _
  refine strip_const hβ (fun z => F z * w z) (hc.mul hw.continuousOn)
    (hd.mul hwd.differentiableOn) ⟨C * Real.exp (|E| * β), fun z h0 h1 => ?_⟩ _ _ (fun t => ?_) (fun t => ?_)
  · rw [norm_mul]
    exact mul_le_mul (hC z h0 h1) (hwn z h0 h1) (norm_nonneg _)
      ((norm_nonneg _).trans (hC z h0 h1))
  · simp only [w, h0]
    rw [mul_comm, ← mul_assoc, ← Complex.exp_add]
    simp
  · simp only [w, h1]
    rw [mul_comm, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    congr 1
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- **Detailed balance from the frozen KMS shape.** If `τ_t B = e^{itE} B` for all real `t`, then
`φ (A * B) = e^{βE} φ (B * A)` for every `A`. -/
theorem detailed_balance {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] (τ : ℝ → 𝔄 → 𝔄) (φ : 𝔄 →ₗ[ℂ] ℂ) {β : ℝ}
    (h : KMSFor τ φ β) (E : ℝ) (A B : 𝔄)
    (hB : ∀ t : ℝ, τ t B = Complex.exp (Complex.I * t * E) • B) :
    φ (A * B) = (Real.exp (β * E) : ℂ) * φ (B * A) := by
  obtain ⟨hβ, hF⟩ := h
  obtain ⟨F, hc, hd, hb, h0, h1⟩ := hF A B
  refine balance_core hβ E F _ _ hc hd hb (fun t => ?_) (fun t => ?_)
  · rw [h0, hB, mul_smul_comm, map_smul, smul_eq_mul]
  · rw [h1, hB, smul_mul_assoc, map_smul, smul_eq_mul]

/-- With the two boundary values exchanged the factor is inverted: `φ (B * A) = e^{βE} φ (A * B)`. -/
theorem detailed_balance_swapped {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] (τ : ℝ → 𝔄 → 𝔄) (φ : 𝔄 →ₗ[ℂ] ℂ)
    {β : ℝ} (h : KMSForSwapped τ φ β) (E : ℝ) (A B : 𝔄)
    (hB : ∀ t : ℝ, τ t B = Complex.exp (Complex.I * t * E) • B) :
    φ (B * A) = (Real.exp (β * E) : ℂ) * φ (A * B) := by
  obtain ⟨hβ, hF⟩ := h
  obtain ⟨F, hc, hd, hb, h0, h1⟩ := hF A B
  refine balance_core hβ E F _ _ hc hd hb (fun t => ?_) (fun t => ?_)
  · rw [h0, hB, smul_mul_assoc, map_smul, smul_eq_mul]
  · rw [h1, hB, mul_smul_comm, map_smul, smul_eq_mul]

/-- **Boltzmann weight.** For an energy raiser `B` (`τ_t B = e^{itE} B`) in a star algebra, the frozen KMS
shape gives `φ (B * B⋆) = e^{-βE} φ (B⋆ * B)`. -/
theorem boltzmann {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] [Star 𝔄] (τ : ℝ → 𝔄 → 𝔄) (φ : 𝔄 →ₗ[ℂ] ℂ) {β : ℝ}
    (h : KMSFor τ φ β) (E : ℝ) (B : 𝔄)
    (hB : ∀ t : ℝ, τ t B = Complex.exp (Complex.I * t * E) • B) :
    φ (B * star B) = (Real.exp (-(β * E)) : ℂ) * φ (star B * B) := by
  rw [detailed_balance τ φ h E (star B) B hB, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

/-- Swapped convention: the factor is `e^{+βE}`. -/
theorem boltzmann_swapped {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] [Star 𝔄] (τ : ℝ → 𝔄 → 𝔄) (φ : 𝔄 →ₗ[ℂ] ℂ)
    {β : ℝ} (h : KMSForSwapped τ φ β) (E : ℝ) (B : 𝔄)
    (hB : ∀ t : ℝ, τ t B = Complex.exp (Complex.I * t * E) • B) :
    φ (B * star B) = (Real.exp (β * E) : ℂ) * φ (star B * B) :=
  detailed_balance_swapped τ φ h E (star B) B hB

section Frozen
open OAI.Heisenberg

/-- The frozen `IsKMS`: detailed balance for every energy raiser of the frozen infinite-volume dynamics. -/
theorem frozen_detailed_balance {d ℓ : ℕ} {β : ℝ} (ω : State d ℓ) (h : IsKMS β ω) (E : ℝ)
    (A B : QuasiLocal d ℓ)
    (hB : ∀ t : ℝ, dynamics d ℓ t B = Complex.exp (Complex.I * t * E) • B) :
    ω.functional (A * B) = (Real.exp (β * E) : ℂ) * ω.functional (B * A) :=
  detailed_balance (dynamics d ℓ) (ω.functional : QuasiLocal d ℓ →ₗ[ℂ] ℂ) h E A B hB

/-- The frozen `IsKMS`: the level an energy raiser reaches is weighted `e^{-βE}`. -/
theorem frozen_boltzmann {d ℓ : ℕ} {β : ℝ} (ω : State d ℓ) (h : IsKMS β ω) (E : ℝ) (B : QuasiLocal d ℓ)
    (hB : ∀ t : ℝ, dynamics d ℓ t B = Complex.exp (Complex.I * t * E) • B) :
    ω.functional (B * star B) = (Real.exp (-(β * E)) : ℂ) * ω.functional (star B * B) :=
  boltzmann (dynamics d ℓ) (ω.functional : QuasiLocal d ℓ →ₗ[ℂ] ℂ) h E B hB

/-- **Energy raisers of the frozen finite-volume dynamics.** In a complete normed `ℂ`-algebra, if
`H * B - B * H = E • B` then `e^{itH} B e^{-itH} = e^{itE} B`, in the frozen `finiteDynamics` shape. -/
theorem evolution_eigen {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H B : 𝔸) (E : ℝ) (hHB : H * B - B * H = (E : ℂ) • B) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * B * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) =
      Complex.exp (Complex.I * t * E) • B := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  set s : ℂ := Complex.I * (t : ℂ)
  set c : 𝔸 := algebraMap ℂ 𝔸 (s * E)
  have hsc : SemiconjBy B (s • H + c) (s • H) := by
    unfold SemiconjBy
    have : H * B = B * H + (E : ℂ) • B := by rw [← hHB]; abel
    simp only [c, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, this, smul_add, smul_smul]
    congr 1
    rw [Algebra.smul_def, Algebra.commutes]
  have h1 := hsc.exp_right
  unfold SemiconjBy at h1
  have hcomm : Commute (s • H) c := Algebra.commutes' _ _ |>.symm
  rw [NormedSpace.exp_add_of_commute hcomm, ← NormedSpace.algebraMap_exp_comm] at h1
  have h2 : NormedSpace.exp (s • H) * B =
      algebraMap ℂ 𝔸 (NormedSpace.exp (s * E)) * (B * NormedSpace.exp (s • H)) := by
    rw [← h1, Algebra.commutes, ← mul_assoc]
  rw [neg_smul, h2]
  simp only [mul_assoc]
  rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, mul_one, ← Algebra.smul_def, ← Complex.exp_eq_exp_ℂ]

instance quasiLocal_complete (d ℓ : ℕ) : CompleteSpace (QuasiLocal d ℓ) :=
  have h : IsClosed (quasiLocalAlgebra d ℓ : Set (SpinOperator d ℓ)) :=
    StarSubalgebra.isClosed_topologicalClosure _
  h.completeSpace_coe

/-- **The frozen finite-volume dynamics** moves an energy raiser of `H_Λ` by the phase `e^{itE}`. -/
theorem frozen_finiteDynamics_eigen {d ℓ : ℕ} (Λ : Finset (Site d)) (B : QuasiLocal d ℓ) (E : ℝ)
    (hHB : hamiltonian d ℓ Λ * B - B * hamiltonian d ℓ Λ = (E : ℂ) • B) (t : ℝ) :
    finiteDynamics d ℓ Λ t B = Complex.exp (Complex.I * t * E) • B :=
  evolution_eigen _ B E hHB t

end Frozen

end AuditKMS

#print axioms AuditKMS.strip_const
#print axioms AuditKMS.detailed_balance
#print axioms AuditKMS.detailed_balance_swapped
#print axioms AuditKMS.boltzmann
#print axioms AuditKMS.boltzmann_swapped
#print axioms AuditKMS.frozen_detailed_balance
#print axioms AuditKMS.frozen_boltzmann
#print axioms AuditKMS.isKMS_iff
#print axioms AuditKMS.evolution_eigen
#print axioms AuditKMS.frozen_finiteDynamics_eigen
