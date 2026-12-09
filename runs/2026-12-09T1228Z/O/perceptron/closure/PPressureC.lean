import Mathlib
import ComparatorChallenges.PerceptronFreeEnergy
import Readings.Perceptron

/-!
# Closure P-pressure-C: reader C's sphere, pressure and pattern space against the frozen statement

Part of REFEREE.md lemmas L0/L4 (bridge "reader C's reading ⇒ OpenAI's frozen statement").

1. `unifSphere_eq`: reader C's `unifSphere N` is OpenAI's `sphereLaw N` (for every `N`; both normalise
   the `toSphere` measure and push it to radius `√N`, in the two orders, and `Measure.map_smul` swaps them).
2. `pressure_eq`: reader C's `pressure` on patterns `g : Fin M → ℝ^N` is OpenAI's `pressure` on the
   reshaped array `toPat g` (for every `N`).
3. `isPatternArray`: the product space `Ξ α = ∀ N, Patterns α N` under `Q α = Measure.infinitePi patternLaw`
   with rows `G α N a ω = toLp 2 (ω N a)` is a pattern array in reader C's sense.
4. `integral_pN_eq`, `tendsto_expectedPressure_of`, `tendsto_patternLaw_of`: reader C's two conclusions,
   for this `Q, G`, give OpenAI's two conclusions (expectation along `N + 1`, probability with strict `<`).
-/

namespace ClosureP

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open OAI.SphericalPerceptronFreeEnergy

noncomputable section

/-! ### Item 1: the sphere measure -/

theorem unifSphere_eq (N : ℕ) : ReaderPC.unifSphere N = sphereLaw N := by
  simp only [ReaderPC.unifSphere, sphereLaw, unitSphereLaw]
  rw [Measure.map_smul]
  fun_prop

/-! ### Item 2: the pressure -/

/-- Reshape reader C's patterns (rows in `EuclideanSpace`) into OpenAI's array. -/
def toPat {α : ℝ} {N : ℕ} (g : Fin (ReaderPC.numPatterns α N) → ReaderPC.Ambient N) : Patterns α N :=
  fun a i => g a i

theorem numPatterns_eq (α : ℝ) (N : ℕ) : ReaderPC.numPatterns α N = patternCount α N := rfl

theorem hamiltonian_eq (α : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ)
    (g : Fin (ReaderPC.numPatterns α N) → ReaderPC.Ambient N) (x : Spin N) :
    ReaderPC.hamiltonian φ g x = hamiltonian α φ N (toPat g) x := by
  simp only [ReaderPC.hamiltonian, hamiltonian, patternField, toPat, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem pressure_eq (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ)
    (g : Fin (ReaderPC.numPatterns α N) → ReaderPC.Ambient N) :
    ReaderPC.pressure α β φ N g = pressure α β φ N (toPat g) := by
  simp only [ReaderPC.pressure, pressure, unifSphere_eq]
  rw [div_eq_inv_mul]
  congr 3
  funext x
  rw [hamiltonian_eq α φ N g x]

/-! ### Item 3: a pattern space for reader C -/

instance patternLaw_isProbabilityMeasure (α : ℝ) (N : ℕ) : IsProbabilityMeasure (patternLaw α N) := by
  unfold patternLaw; infer_instance

/-- The pattern space: one frozen pattern array for every `N`. -/
abbrev Ξ (α : ℝ) : Type := ∀ N : ℕ, Patterns α N

/-- Independent coupling across `N` of the frozen pattern laws. -/
def Q (α : ℝ) : Measure (Ξ α) := Measure.infinitePi (fun N => patternLaw α N)

/-- Row `a` of the array at size `N`, as a vector of `EuclideanSpace`. -/
def G (α : ℝ) (N : ℕ) (a : Fin (ReaderPC.numPatterns α N)) (ω : Ξ α) : ReaderPC.Ambient N :=
  WithLp.toLp 2 (ω N a)

instance Q_isProbabilityMeasure (α : ℝ) : IsProbabilityMeasure (Q α) := by
  unfold Q; infer_instance

theorem measurable_G (α : ℝ) (N : ℕ) (a : Fin (ReaderPC.numPatterns α N)) :
    Measurable (G α N a) := by
  unfold G; fun_prop

theorem map_eval_Q (α : ℝ) (N : ℕ) : (Q α).map (fun ω => ω N) = patternLaw α N :=
  Measure.infinitePi_map_eval _ N

theorem map_rows_patternLaw (α : ℝ) (N : ℕ) :
    (patternLaw α N).map (fun (x : Patterns α N) (a : Fin (patternCount α N)) => WithLp.toLp 2 (x a)) =
      Measure.pi (fun _ : Fin (patternCount α N) => stdGaussian (ReaderPC.Ambient N)) := by
  rw [patternLaw, Measure.pi_map_pi (fun _ => by fun_prop)]
  simp_rw [map_pi_eq_stdGaussian]

theorem map_rows (α : ℝ) (N : ℕ) :
    (Q α).map (fun ω a => G α N a ω) =
      Measure.pi (fun _ : Fin (ReaderPC.numPatterns α N) => stdGaussian (ReaderPC.Ambient N)) := by
  have h : (fun ω a => G α N a ω) =
      (fun (x : Patterns α N) (a : Fin (ReaderPC.numPatterns α N)) => WithLp.toLp 2 (x a)) ∘
        (fun ω : Ξ α => ω N) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (measurable_pi_apply N), map_eval_Q]
  exact map_rows_patternLaw α N

theorem map_G (α : ℝ) (N : ℕ) (a : Fin (ReaderPC.numPatterns α N)) :
    (Q α).map (G α N a) = stdGaussian (ReaderPC.Ambient N) := by
  have h : G α N a = (fun y : Fin (ReaderPC.numPatterns α N) → ReaderPC.Ambient N => y a) ∘
      (fun ω a => G α N a ω) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (measurable_pi_iff.mpr (measurable_G α N)), map_rows,
    (measurePreserving_eval _ a).map_eq]

theorem iIndepFun_G (α : ℝ) (N : ℕ) : iIndepFun (fun a => G α N a) (Q α) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun a => (measurable_G α N a).aemeasurable), map_rows]
  simp_rw [map_G]

theorem isPatternArray (α : ℝ) : ReaderPC.IsPatternArray α (Q α) (G α) :=
  ⟨inferInstance, fun N => ⟨measurable_G α N, iIndepFun_G α N, map_G α N⟩⟩

/-! ### Item 4: transfer of the two conclusions -/

theorem measurable_pressure (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) :
    Measurable (pressure α β φ N) := by
  have hF : StronglyMeasurable (Function.uncurry fun (g : Patterns α N) (x : Spin N) =>
      Real.exp (β * hamiltonian α φ N g x)) := by
    apply Continuous.stronglyMeasurable
    unfold hamiltonian patternField
    fun_prop
  have : SFinite (sphereLaw N) := by unfold sphereLaw unitSphereLaw; infer_instance
  exact ((hF.integral_prod_right (ν := sphereLaw N)).measurable.log).div_const _

theorem pN_eq (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) (ω : Ξ α) :
    ReaderPC.pN α β φ (G α) N ω = pressure α β φ N (ω N) := by
  rw [ReaderPC.pN, pressure_eq]; rfl

theorem integral_pN_eq (α β : ℝ) (φ : ℝ →ᵇ ℝ) (N : ℕ) :
    ∫ ω, ReaderPC.pN α β φ (G α) N ω ∂(Q α) = expectedPressure α β φ N := by
  simp_rw [pN_eq]
  rw [expectedPressure, ← map_eval_Q,
    integral_map (measurable_pi_apply N).aemeasurable (measurable_pressure α β φ N).aestronglyMeasurable]

theorem tendsto_expectedPressure_of (α β : ℝ) (φ : ℝ →ᵇ ℝ) {L : ℝ}
    (h : Tendsto (fun N : ℕ => ∫ ω, ReaderPC.pN α β φ (G α) N ω ∂(Q α)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => expectedPressure α β φ (N + 1)) atTop (𝓝 L) := by
  simp_rw [integral_pN_eq] at h
  exact h.comp (tendsto_add_atTop_nat 1)

theorem tendsto_patternLaw_of (α β : ℝ) (φ : ℝ →ᵇ ℝ) {L : ℝ}
    (h : TendstoInMeasure (Q α) (fun (N : ℕ) (ω : Ξ α) => ReaderPC.pN α β φ (G α) N ω) atTop
      (fun _ => L)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => patternLaw α (N + 1)
        {g | ε < |pressure α β φ (N + 1) g - L|}) atTop (𝓝 0) := by
  intro ε hε
  have h1 := (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
    (fun N => ?_)
  simp only [Function.comp_apply]
  rw [← map_eval_Q]
  rw [Measure.map_apply (measurable_pi_apply (N + 1))
    (measurableSet_lt measurable_const ((measurable_pressure α β φ (N + 1)).sub_const L).abs)]
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  rw [pN_eq, edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal hω.le

/-- Both of reader C's limit conclusions, for this `Q, G`, give the two limit conjuncts of `main`. -/
theorem frozen_limits_of_reading (α β : ℝ) (φ : ℝ →ᵇ ℝ) {L : ℝ}
    (hE : Tendsto (fun N : ℕ => ∫ ω, ReaderPC.pN α β φ (G α) N ω ∂(Q α)) atTop (𝓝 L))
    (hP : TendstoInMeasure (Q α) (fun (N : ℕ) (ω : Ξ α) => ReaderPC.pN α β φ (G α) N ω) atTop
      (fun _ => L)) :
    Tendsto (fun N : ℕ => expectedPressure α β φ (N + 1)) atTop (𝓝 L) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ => patternLaw α (N + 1)
          {g | ε < |pressure α β φ (N + 1) g - L|}) atTop (𝓝 0) :=
  ⟨tendsto_expectedPressure_of α β φ hE, tendsto_patternLaw_of α β φ hP⟩

end

end ClosureP

#print axioms ClosureP.unifSphere_eq
#print axioms ClosureP.pressure_eq
#print axioms ClosureP.isPatternArray
#print axioms ClosureP.measurable_pressure
#print axioms ClosureP.integral_pN_eq
#print axioms ClosureP.tendsto_expectedPressure_of
#print axioms ClosureP.tendsto_patternLaw_of
#print axioms ClosureP.frozen_limits_of_reading
