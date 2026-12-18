import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Readings.Heisenberg
import Closure.HL.HFrozen
import Closure.HL.HCompareC
import Closure.HL.HDynC
import Closure.HL.HDynAutC
import Closure.HL.HModelC

/-!
# Closure.HClosureC (O157 closure, run 2026-12-09T1228Z)

Reader C's reading of OpenAI's Heisenberg theorem against the frozen statement.

Reader C defined the quasi-local algebra abstractly (`ReaderHC.QLA n d`: any C*-algebra with injective,
compatible unital *-embeddings of the local matrix algebras, dense union, translation automorphisms) and stated
`thm:main` for every such model and every dynamics `τ` that is the box limit of the local dynamics
(`ReaderHC.IsDynamics`). The pieces:
* `Closure.HModelC`: reader A's concrete algebra is a model `modelA n d`, and `toQ : (modelA n d).A ≃⋆ₐ QuasiLocal d n`
  carries its embeddings, translations, `S_0^z` and box dynamics to the frozen ones;
* `Closure.HCompareC`: any two models are isometrically *-isomorphic compatibly with the embeddings (`compare`),
  hence with translations and box dynamics (uniqueness of the completion);
* `Closure.HDynC`, `Closure.HDynAutC`: the frozen `H_Λ` is self-adjoint, `finiteDynamics` is isometric, and under
  `DynamicsConverges` each `dynamics d ℓ t` is a *-automorphism with inverse `dynamics d ℓ (-t)`.

Main results: `C_of_frozen : FrozenMain → C_main_Stmt`, `frozen_of_C : C_main_Stmt → C_dyn3_Stmt → FrozenMain`,
`C_dyn3_of_frozen : FrozenMain → C_dyn3_Stmt`, `frozen_iff_C : FrozenMain ↔ C_main_Stmt ∧ C_dyn3_Stmt`, and
`frozen_of_C_full` with reader C's own `reading_dynamics` statement (`C_dyn_Stmt`).
-/

namespace ClosureH

open Filter Topology

/-! ## Reader C's statements, copied character for character from `Readings.lean` -/

section Statements

open ReaderHC

/-- Reader C's `reading_main` statement. -/
def C_main_Stmt : Prop :=
    ∀ d : ℕ, 3 ≤ d → ∀ n : ℕ, 1 ≤ n →
      ∃ β0 : ℝ, 0 < β0 ∧
        ∀ M : QLA n d, ∀ τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A), IsDynamics M τ →
          ∀ β : ℝ, β0 ≤ β →
            ∃ ω : M.A →L[ℂ] ℂ,
              IsKMS M τ β ω ∧
              (∀ (x : Site d) (a : M.A), ω (M.T x a) = ω a) ∧
              (ω (S0z M)).im = 0 ∧ spin n / 4 ≤ (ω (S0z M)).re

/-- Reader C's `reading_dynamics` statement. -/
def C_dyn_Stmt : Prop :=
    ∀ (n d : ℕ) (M : QLA n d), ∃ τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A), IsDynamics M τ

/-- The part of `C_dyn_Stmt` the frozen statement is compared with: `d ≥ 3`, `n ≥ 1` (the frozen statement asserts
convergence of the dynamics only there). -/
def C_dyn3_Stmt : Prop :=
    ∀ d : ℕ, 3 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ M : QLA n d, ∃ τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A), IsDynamics M τ

/-- Reader C's `reading_exists` statement (stated by reader C as a `sorry` "by design"). -/
def C_exists_Stmt : Prop := ∀ (d n : ℕ), Nonempty (QLA n d)

/-- The copies are exact: they are the types of the reading theorems (only inspected, never applied). -/
example : C_main_Stmt = type_of% @ReaderHC.reading_main := rfl

example : C_exists_Stmt = type_of% @ReaderHC.reading_exists := rfl

example : C_dyn_Stmt = type_of% @ReaderHC.reading_dynamics := rfl

end Statements

open OAI.Heisenberg

attribute [-instance] isClosed_quasiLocal

noncomputable section

variable {n d : ℕ}

/-! ## Boxes -/

theorem boxC_eq (d k : ℕ) : ReaderHC.box d k = box d k := box_eq_C k

theorem exists_box_superset (G : Finset (ReaderHC.Site d)) : ∃ K : ℕ, ∀ k, K ≤ k → G ⊆ ReaderHC.box d k := by
  classical
  refine ⟨G.sup fun x => (Finset.univ : Finset (Fin d)).sup fun i => (x i).natAbs, fun k hk x hx => ?_⟩
  rw [boxC_eq, box, Fintype.mem_piFinset]
  intro i
  have h1 : (x i).natAbs ≤ (Finset.univ : Finset (Fin d)).sup fun i => (x i).natAbs :=
    Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  have h2 : ((Finset.univ : Finset (Fin d)).sup fun i => (x i).natAbs) ≤
      G.sup fun x => (Finset.univ : Finset (Fin d)).sup fun i => (x i).natAbs :=
    Finset.le_sup (f := fun x => (Finset.univ : Finset (Fin d)).sup fun i => (x i).natAbs) hx
  have h3 : ((x i).natAbs : ℤ) ≤ k := by exact_mod_cast h1.trans (h2.trans hk)
  rw [Finset.mem_Icc]
  constructor <;> cases abs_le.mp (Int.abs_eq_natAbs (x i) ▸ h3) <;> omega

/-! ## The frozen dynamics on the model -/

/-- The frozen dynamics, carried to the model `modelA`. -/
def sigmaA (n d : ℕ) (t : ℝ) (a : (modelA n d).A) : (modelA n d).A :=
  (toQ n d).symm (dynamics d n t (toQ n d a))

theorem continuous_sigmaA (hconv : DynamicsConverges d n) (t : ℝ) : Continuous (sigmaA n d t) :=
  (continuous_toQ_symm n d).comp ((lipschitz_dynamics hconv t).continuous.comp (continuous_toQ n d))

theorem tendsto_sigmaA (hconv : DynamicsConverges d n) (t : ℝ) (G : Finset (ReaderHC.Site d))
    (B : ReaderHC.LocalAlg n G) :
    Tendsto (fun k : ℕ => (modelA n d).ι (ReaderHC.box d k)
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • ReaderHC.hamiltonian n (ReaderHC.box d k)) *
        ReaderHC.liftTo (ReaderHC.box d k) G B *
        NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ReaderHC.hamiltonian n (ReaderHC.box d k))))
      atTop (𝓝 (sigmaA n d t ((modelA n d).ι G B))) := by
  obtain ⟨K, hK⟩ := exists_box_superset G
  have h := ((continuous_toQ_symm n d).tendsto _).comp (hconv t (toQ n d ((modelA n d).ι G B)))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  simp only [Function.comp_apply]
  rw [← toQ_boxDyn t G B k (hK k hk), StarAlgEquiv.symm_apply_apply]

/-! ## The frozen statement implies reader C's -/

/-- The comparison map from any model to the frozen algebra. -/
def PhiC (M : ReaderHC.QLA n d) : M.A →⋆ₐ[ℂ] QuasiLocal d n :=
  (toQ n d).toStarAlgHom.comp (compare M (modelA n d))

theorem PhiC_apply (M : ReaderHC.QLA n d) (a : M.A) : PhiC M a = toQ n d (compare M (modelA n d) a) := rfl

theorem continuous_PhiC (M : ReaderHC.QLA n d) : Continuous (PhiC M) :=
  (continuous_toQ n d).comp (continuous_compare _ _)

theorem PhiC_dyn (hconv : DynamicsConverges d n) (M : ReaderHC.QLA n d) (τ : ℝ → (M.A ≃⋆ₐ[ℂ] M.A))
    (hτ : ReaderHC.IsDynamics M τ) (t : ℝ) (a : M.A) :
    PhiC M (τ t a) = dynamics d n t (PhiC M a) := by
  rw [PhiC_apply, compare_dyn M (modelA n d) τ hτ (sigmaA n d)
    (continuous_sigmaA hconv) (tendsto_sigmaA hconv) t a, sigmaA, StarAlgEquiv.apply_symm_apply]
  rfl

theorem PhiC_T (M : ReaderHC.QLA n d) (x : ReaderHC.Site d) (a : M.A) :
    PhiC M (M.T x a) = translation d n x (PhiC M a) := by
  rw [PhiC_apply, compare_T, toQ_T]
  rfl

theorem PhiC_S0z (M : ReaderHC.QLA n d) : PhiC M (ReaderHC.S0z M) = spinZ d n 0 := by
  rw [PhiC_apply, ReaderHC.S0z, compare_ι, ← toQ_S0z]
  rfl

/-- A frozen state pulled back to a model. -/
def pullC (M : ReaderHC.QLA n d) (ω : State d n) : M.A →L[ℂ] ℂ :=
  ω.functional.comp ⟨(PhiC M).toLinearMap, continuous_PhiC M⟩

theorem pullC_apply (M : ReaderHC.QLA n d) (ω : State d n) (a : M.A) :
    pullC M ω a = ω.functional (PhiC M a) := rfl

theorem spin_div_four (n : ℕ) : ReaderHC.spin n / 4 = (n : ℝ) / 8 := by
  unfold ReaderHC.spin; ring

/-- A bounded function on the closed strip, cut off to `0` outside it. -/
def cutoff (β : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im ∧ z.im ≤ β then F z else 0

theorem C_of_frozen : FrozenMain → C_main_Stmt := by
  intro H d hd n hn
  obtain ⟨hconv, β₀, hβ₀, hβ⟩ := H d n hd hn
  refine ⟨β₀, hβ₀, fun M τ hτ β hβ' => ?_⟩
  obtain ⟨ω, hTI, hKMS, him, hre⟩ := hβ β hβ'
  refine ⟨pullC M ω, ⟨hKMS.1, ⟨?_, fun a => ?_⟩, fun A B => ?_⟩, fun x a => ?_, ?_, ?_⟩
  · rw [pullC_apply, map_one]
    exact ω.normalized
  · refine ⟨(ω.functional (PhiC M (star a * a))).re, ?_, ?_⟩
    · rw [pullC_apply]
      apply Complex.ext
      · simp
      · rw [Complex.ofReal_im, map_mul, map_star]
        exact (ω.positive _).1
    · rw [map_mul, map_star]
      exact (ω.positive _).2
  · obtain ⟨F, hc, hdf, ⟨C, hC⟩, h1, h2⟩ := hKMS.2 (PhiC M A) (PhiC M B)
    refine ⟨cutoff β F, ?_, ?_, ?_, fun t => ?_, fun t => ?_⟩
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨max C 0, ?_⟩
      rintro _ ⟨z, rfl⟩
      unfold cutoff
      split_ifs with h
      · exact (hC z h.1 h.2).trans (le_max_left _ _)
      · simp
    · exact hc.congr fun z hz => if_pos hz
    · exact hdf.congr fun z hz => if_pos ⟨hz.1.le, hz.2.le⟩
    · have hz : 0 ≤ (t : ℂ).im ∧ (t : ℂ).im ≤ β := by simp [hKMS.1.le]
      rw [cutoff, if_pos hz, h1, pullC_apply, map_mul (PhiC M), PhiC_dyn hconv M τ hτ]
    · have hz : 0 ≤ ((t : ℂ) + (β : ℂ) * Complex.I).im ∧ ((t : ℂ) + (β : ℂ) * Complex.I).im ≤ β := by
        simp [hKMS.1.le]
      rw [cutoff, if_pos hz, mul_comm (β : ℂ) Complex.I, h2, pullC_apply, map_mul (PhiC M),
        PhiC_dyn hconv M τ hτ]
  · rw [pullC_apply, pullC_apply, PhiC_T]
    exact hTI x _
  · rw [pullC_apply, PhiC_S0z]
    exact him
  · rw [pullC_apply, PhiC_S0z, spin_div_four]
    exact hre

/-! ## Reader C's statement and its dynamics imply the frozen statement -/

theorem conv_of_C (τ : ℝ → ((modelA n d).A ≃⋆ₐ[ℂ] (modelA n d).A)) (hτ : ReaderHC.IsDynamics (modelA n d) τ)
    (t : ℝ) (A : QuasiLocal d n) :
    Tendsto (fun k : ℕ => finiteDynamics d n (box d k) t A) atTop
      (𝓝 (toQ n d (τ t ((toQ n d).symm A)))) := by
  have hg : Continuous fun A : QuasiLocal d n => toQ n d (τ t ((toQ n d).symm A)) :=
    (continuous_toQ n d).comp ((continuous_starAlgEquiv (τ t)).comp (continuous_toQ_symm n d))
  have hS : DenseRange (fun p : (Σ G : Finset (ReaderHC.Site d), ReaderHC.LocalAlg n G) =>
      toQ n d ((modelA n d).ι p.1 p.2)) :=
    (toQ n d).surjective.denseRange.comp (denseRange_local (modelA n d)) (continuous_toQ n d)
  refine tendsto_of_dense (fun k => finiteDynamics d n (box d k) t)
    (fun k => lipschitz_finiteDynamics _ t) _ hg _ hS ?_ A
  rintro _ ⟨⟨G, B⟩, rfl⟩
  obtain ⟨K, hK⟩ := exists_box_superset G
  have h := ((continuous_toQ n d).tendsto _).comp (hτ t G B)
  simp only [StarAlgEquiv.symm_apply_apply]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  exact toQ_boxDyn t G B k (hK k hk)

theorem dynConv_of_C (τ : ℝ → ((modelA n d).A ≃⋆ₐ[ℂ] (modelA n d).A))
    (hτ : ReaderHC.IsDynamics (modelA n d) τ) : DynamicsConverges d n := by
  intro t A
  have h := conv_of_C τ hτ t A
  rw [show dynamics d n t A = toQ n d (τ t ((toQ n d).symm A)) from h.limUnder_eq]
  exact h

theorem dynamics_eq_of_C (τ : ℝ → ((modelA n d).A ≃⋆ₐ[ℂ] (modelA n d).A))
    (hτ : ReaderHC.IsDynamics (modelA n d) τ) (t : ℝ) (A : QuasiLocal d n) :
    (toQ n d).symm (dynamics d n t A) = τ t ((toQ n d).symm A) := by
  rw [show dynamics d n t A = toQ n d (τ t ((toQ n d).symm A)) from (conv_of_C τ hτ t A).limUnder_eq,
    StarAlgEquiv.symm_apply_apply]

set_option synthInstance.maxHeartbeats 200000 in
/-- A model state pushed to a frozen `State`. -/
def pushC (ω : (modelA n d).A →L[ℂ] ℂ) (hω : ReaderHC.IsState ω) : State d n where
  functional := ω.comp ⟨(toQ n d).symm.toStarAlgHom.toLinearMap, continuous_toQ_symm n d⟩
  normalized := by
    show ω ((toQ n d).symm 1) = 1
    rw [map_one]
    exact hω.1
  positive A := by
    obtain ⟨r, hr, hr0⟩ := hω.2 ((toQ n d).symm A)
    show (ω ((toQ n d).symm (star A * A))).im = 0 ∧ 0 ≤ (ω ((toQ n d).symm (star A * A))).re
    rw [map_mul, map_star, hr]
    simpa using hr0

theorem pushC_apply (ω : (modelA n d).A →L[ℂ] ℂ) (hω : ReaderHC.IsState ω) (A : QuasiLocal d n) :
    (pushC ω hω).functional A = ω ((toQ n d).symm A) := rfl

theorem toQ_symm_translation (x : Site d) (A : QuasiLocal d n) :
    (toQ n d).symm (translation d n x A) = (modelA n d).T x ((toQ n d).symm A) := by
  rw [StarAlgEquiv.symm_apply_eq, toQ_T, StarAlgEquiv.apply_symm_apply]

theorem frozen_of_C : C_main_Stmt → C_dyn3_Stmt → FrozenMain := by
  intro HC HD d n hd hn
  obtain ⟨τ, hτ⟩ := HD d hd n hn (modelA n d)
  have hconv : DynamicsConverges d n := dynConv_of_C τ hτ
  obtain ⟨β₀, hβ₀, hβ⟩ := HC d hd n hn
  refine ⟨hconv, β₀, hβ₀, fun β hβ' => ?_⟩
  obtain ⟨ω, hK, hT, him, hre⟩ := hβ (modelA n d) τ hτ β hβ'
  refine ⟨pushC ω hK.2.1, fun x A => ?_, ⟨hK.1, fun A B => ?_⟩, ?_, ?_⟩
  · rw [pushC_apply, pushC_apply, toQ_symm_translation]
    exact hT x _
  · obtain ⟨F, hb, hc, hdf, h1, h2⟩ := hK.2.2 ((toQ n d).symm A) ((toQ n d).symm B)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    refine ⟨F, hc, hdf, ⟨C, fun z _ _ => hC _ ⟨z, rfl⟩⟩, fun t => ?_, fun t => ?_⟩
    · rw [h1, pushC_apply, map_mul ((toQ n d).symm), dynamics_eq_of_C τ hτ]
    · rw [mul_comm Complex.I (β : ℂ), h2, pushC_apply, map_mul ((toQ n d).symm), dynamics_eq_of_C τ hτ]
  · have hz : (toQ n d).symm (spinZ d n 0) = ReaderHC.S0z (modelA n d) := by
      rw [StarAlgEquiv.symm_apply_eq, toQ_S0z]
    rw [pushC_apply, hz]
    exact him
  · have hz : (toQ n d).symm (spinZ d n 0) = ReaderHC.S0z (modelA n d) := by
      rw [StarAlgEquiv.symm_apply_eq, toQ_S0z]
    rw [pushC_apply, hz, ← spin_div_four]
    exact hre

/-- With reader C's own `reading_dynamics` statement (for all `n`, `d`) as the dynamics hypothesis. -/
theorem frozen_of_C_full : C_main_Stmt → C_dyn_Stmt → FrozenMain := fun HC HD =>
  frozen_of_C HC fun d _ n _ M => HD n d M

/-! ## The frozen statement gives reader C's dynamics on every model -/

theorem isDynamics_model (hconv : DynamicsConverges d n) :
    ReaderHC.IsDynamics (modelA n d) (fun t => ((toQ n d).trans (dynEquiv hconv t)).trans (toQ n d).symm) := by
  intro t G B
  exact tendsto_sigmaA hconv t G B

theorem C_dyn3_of_frozen : FrozenMain → C_dyn3_Stmt := by
  intro H d hd n hn M
  have hconv := (H d n hd hn).1
  exact ⟨_, isDynamics_transport M (modelA n d) _ (isDynamics_model hconv)⟩

/-- Reader C's `reading_exists`, proved: reader A's operator algebra is a model, so reader C's quantification over
all models is not vacuous. -/
theorem C_exists_proved : C_exists_Stmt := fun d n => ⟨modelA n d⟩

/-- Exact equivalence: the frozen statement is reader C's main statement together with reader C's dynamics
(existence of a box-limit dynamics on every model), for `d ≥ 3`, `n ≥ 1`. -/
theorem frozen_iff_C : FrozenMain ↔ C_main_Stmt ∧ C_dyn3_Stmt :=
  ⟨fun H => ⟨C_of_frozen H, C_dyn3_of_frozen H⟩, fun H => frozen_of_C H.1 H.2⟩

end

end ClosureH

#print axioms ClosureH.C_of_frozen
#print axioms ClosureH.frozen_of_C
#print axioms ClosureH.frozen_of_C_full
#print axioms ClosureH.C_dyn3_of_frozen
#print axioms ClosureH.frozen_iff_C
#print axioms ClosureH.C_exists_proved
