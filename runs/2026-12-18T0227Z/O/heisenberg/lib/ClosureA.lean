import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Readings.Heisenberg
import Closure.HL.HFrozen
import Closure.HL.HBasic
import Closure.HL.HStates
import Closure.HL.HEdges

/-!
# Closure.HClosureA (O157 closure, run 2026-12-09T0828Z)

Reader A's reading of the Heisenberg theorem against the frozen statement.

Transport: the configuration types are equivalent (`confEquiv : ReaderHA.Conf d ℓ ≃ Configuration d ℓ`,
a function with finite support is a finsupp), which gives the unitary `U = l2Reindex confEquiv` between the
two `ℓ²` spaces and the star-algebra isomorphism `Phi = U.conjStarAlgEquiv` of bounded operators. `Phi`
maps reader A's matrix units `matUnit F s t` (any finite `F`) to products of frozen matrix units, the
single-site operators `localOp {x} (siteMat x M)` to `siteOp x M`, hence reader A's `QL` onto
`quasiLocalAlgebra`; its restriction `Psi : QLT d ℓ ≃⋆ₐ[ℂ] QuasiLocal d ℓ` maps `ham Λ` to
`hamiltonian d ℓ Λ`, `Sz0` to `spinZ d ℓ 0`, `tauLoc` to `finiteDynamics`, `tau` to `dynamics` (when
the frozen `DynamicsConverges` holds), and conjugation by reader A's `Uop x`, `Uinv x` to
`translation d ℓ x` (same direction, `x`, not `-x`).

Main results: `A_of_frozen`, `frozen_of_A`, `frozen_of_A_boxes` (the weakest dynamics hypothesis used),
`A_dynBoxes_of_frozen`.
-/

namespace ClosureH

open scoped ComplexOrder
open Filter Topology

/-! ## Reader A's statements, copied character for character from `Readings.lean` -/

section Statements

open ReaderHA

/-- Reader A's `reading_main` statement. -/
def A_main_Stmt : Prop :=
    ∀ d : ℕ, 3 ≤ d → ∀ twoS : ℕ, 1 ≤ twoS →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        ∃ ω : QLT d twoS →ₗ[ℂ] ℂ,
          IsState ω ∧ IsTranslInv ω ∧ IsKMS β ω ∧
          (((spinS twoS / 4 : ℝ)) : ℂ) ≤ ω (Sz0 d twoS)

/-- Reader A's `reading_dynamics` statement, quantified over `d twoS` as in the reading. -/
def A_dyn_Stmt : Prop := ∀ (d twoS : ℕ),
    (∀ Λ : ℕ → Finset (Site d), (∀ n, IsBox (Λ n)) → Monotone Λ → (∀ x, ∃ n, x ∈ Λ n) →
      ∀ (t : ℝ) (A : QLT d twoS), Tendsto (fun n => tauLoc (Λ n) t A) atTop (𝓝 (tau t A))) ∧
    ∀ A : QLT d twoS, Continuous fun t : ℝ => tau t A

/-- The weakest dynamics hypothesis `frozen_of_A` uses: for `d ≥ 3`, `twoS ≥ 1`, the local dynamics
along the boxes `[-n, n]^d` has a norm limit. -/
def A_dynBoxes_Stmt : Prop := ∀ (d twoS : ℕ), 3 ≤ d → 1 ≤ twoS →
    ∀ (t : ℝ) (A : QLT d twoS), ∃ L : QLT d twoS,
      Tendsto (fun n => tauLoc (box d n) t A) atTop (𝓝 L)

/-- The copies are exact: they are the types of the reading theorems (checked by elaboration; the
reading theorems are only inspected for their types, never applied). -/
example : A_main_Stmt = type_of% @ReaderHA.reading_main := rfl

example : A_dyn_Stmt = type_of% @ReaderHA.reading_dynamics := rfl

end Statements

open OAI.Heisenberg
open scoped Matrix

/- `Closure.HStates` declares `IsClosed (quasiLocalAlgebra d ℓ)` as a global instance, which makes
`QuasiLocal d ℓ` a C*-algebra and gives it new instance paths for its module and topology; the
frozen statement was elaborated without it, and unifying the two paths times out. It is switched
off here (and used explicitly where completeness is needed). -/
attribute [-instance] isClosed_quasiLocal

noncomputable section

variable {d ℓ : ℕ}

/-! ## The equivalence of configuration types and the unitary -/

/-- Reader A's finitely supported configurations are the frozen finsupp configurations. -/
def confEquiv (d ℓ : ℕ) : ReaderHA.Conf d ℓ ≃ Configuration d ℓ where
  toFun σ := Finsupp.ofSupportFinite σ.1 σ.2
  invFun c := ⟨c, c.hasFiniteSupport⟩
  left_inv _ := rfl
  right_inv _ := Finsupp.ext fun _ => rfl

theorem confEquiv_apply (σ : ReaderHA.Conf d ℓ) (y : Site d) : confEquiv d ℓ σ y = σ.1 y := rfl

theorem confEquiv_symm_apply (c : Configuration d ℓ) (y : Site d) :
    ((confEquiv d ℓ).symm c).1 y = c y := rfl

/-- The unitary `ℓ²(Conf) → ℓ²(Configuration)`. -/
def U (d ℓ : ℕ) : ReaderHA.Hil d ℓ ≃ₗᵢ[ℂ] SpinHilbert d ℓ := l2Reindex (confEquiv d ℓ)

theorem U_apply (ψ : ReaderHA.Hil d ℓ) (c : Configuration d ℓ) :
    U d ℓ ψ c = ψ ((confEquiv d ℓ).symm c) := rfl

theorem U_symm_apply (v : SpinHilbert d ℓ) (σ : ReaderHA.Conf d ℓ) :
    (U d ℓ).symm v σ = v (confEquiv d ℓ σ) := rfl

/-- The star-algebra isomorphism of bounded operators induced by `U`. -/
def Phi (d ℓ : ℕ) : ReaderHA.BH d ℓ ≃⋆ₐ[ℂ] SpinOperator d ℓ := (U d ℓ).conjStarAlgEquiv

theorem Phi_apply (T : ReaderHA.BH d ℓ) (v : SpinHilbert d ℓ) (c : Configuration d ℓ) :
    Phi d ℓ T v c = T ((U d ℓ).symm v) ((confEquiv d ℓ).symm c) := rfl

theorem Phi_isometry : Isometry (Phi d ℓ) := StarAlgEquiv.isometry (Phi d ℓ)

theorem Phi_symm_isometry : Isometry (Phi d ℓ).symm := StarAlgEquiv.isometry (Phi d ℓ).symm

theorem Phi_norm (T : ReaderHA.BH d ℓ) : ‖Phi d ℓ T‖ = ‖T‖ :=
  Phi_isometry.norm_map_of_map_zero (map_zero _) T

theorem Phi_symm_norm (T : SpinOperator d ℓ) : ‖(Phi d ℓ).symm T‖ = ‖T‖ :=
  Phi_symm_isometry.norm_map_of_map_zero (map_zero _) T

/-! ## Reader A's operators pointwise -/

theorem permOp_apply (e : ReaderHA.Conf d ℓ ≃ ReaderHA.Conf d ℓ) (ψ : ReaderHA.Hil d ℓ)
    (σ : ReaderHA.Conf d ℓ) : ReaderHA.permOp e ψ σ = ψ (e σ) := rfl

theorem matUnit_apply (F : Finset (Site d)) (s t : F → ReaderHA.Lbl ℓ) (ψ : ReaderHA.Hil d ℓ)
    (σ : ReaderHA.Conf d ℓ) :
    ReaderHA.matUnit F s t ψ σ =
      if ReaderHA.restrict F σ = s then ψ (ReaderHA.replace F σ t) else 0 := by
  by_cases h : ReaderHA.restrict F σ = s
  · rw [if_pos h]
    change (if ReaderHA.restrict F σ = s then ψ (ReaderHA.swapMap F s t σ) else 0) = _
    rw [if_pos h]
    simp [ReaderHA.swapMap, h]
  · rw [if_neg h]
    change (if ReaderHA.restrict F σ = s then ψ (ReaderHA.swapMap F s t σ) else 0) = _
    rw [if_neg h]

/-- Overwrite a frozen configuration on `F` with the values of `t`. -/
def fillF (F : Finset (Site d)) (t : Site d → Level ℓ) (c : Configuration d ℓ) :
    Configuration d ℓ :=
  confEquiv d ℓ (ReaderHA.replace F ((confEquiv d ℓ).symm c) (fun y => t y))

theorem fillF_apply (F : Finset (Site d)) (t : Site d → Level ℓ) (c : Configuration d ℓ)
    (y : Site d) : fillF F t c y = if y ∈ F then t y else c y := by
  by_cases h : y ∈ F
  · rw [if_pos h]
    change (if h' : y ∈ F then t y else c y) = t y
    rw [dif_pos h]
  · rw [if_neg h]
    change (if h' : y ∈ F then t y else c y) = c y
    rw [dif_neg h]

theorem Phi_matUnit_apply (F : Finset (Site d)) (s t : Site d → Level ℓ) (v : SpinHilbert d ℓ)
    (c : Configuration d ℓ) :
    Phi d ℓ (ReaderHA.matUnit F (fun y : F => s y) (fun y : F => t y)) v c =
      if (∀ y ∈ F, c y = s y) then v (fillF F t c) else 0 := by
  rw [Phi_apply, matUnit_apply]
  by_cases h : ∀ y ∈ F, c y = s y
  · have h' : ReaderHA.restrict F ((confEquiv d ℓ).symm c) = fun y : F => s y :=
      funext fun y => h y y.2
    rw [if_pos h, if_pos h']
    rfl
  · have h' : ¬ ReaderHA.restrict F ((confEquiv d ℓ).symm c) = fun y : F => s y :=
      fun hr => h fun y hy => congrFun hr ⟨y, hy⟩
    rw [if_neg h, if_neg h']

theorem Phi_matUnit_empty (s t : Site d → Level ℓ) :
    Phi d ℓ (ReaderHA.matUnit (∅ : Finset (Site d)) (fun y : (∅ : Finset (Site d)) => s y)
      (fun y : (∅ : Finset (Site d)) => t y)) = 1 := by
  ext v c
  have hfill : fillF ∅ t c = c := Finsupp.ext fun y => by
    rw [fillF_apply, if_neg (Finset.notMem_empty y)]
  rw [Phi_matUnit_apply, if_pos (fun y hy => absurd hy (Finset.notMem_empty y)), op_one_apply,
    hfill]

theorem Phi_matUnit_insert (x : Site d) (F : Finset (Site d)) (hx : x ∉ F)
    (s t : Site d → Level ℓ) :
    Phi d ℓ (ReaderHA.matUnit (insert x F) (fun y : (insert x F : Finset (Site d)) => s y)
      (fun y : (insert x F : Finset (Site d)) => t y)) =
      matrixUnit d ℓ x (s x) (t x) *
        Phi d ℓ (ReaderHA.matUnit F (fun y : F => s y) (fun y : F => t y)) := by
  ext v c
  rw [op_mul_apply, Phi_matUnit_apply, matrixUnit_apply]
  by_cases hc : c x = s x
  · rw [if_pos hc, Phi_matUnit_apply]
    have hF : ∀ y ∈ F, (c.update x (t x)) y = c y := fun y hy => by
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      rw [Finsupp.update_apply, if_neg hyx]
    by_cases h : ∀ y ∈ F, c y = s y
    · have h1 : ∀ y ∈ insert x F, c y = s y := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hc
        · exact h y hy
      have h2 : ∀ y ∈ F, (c.update x (t x)) y = s y := fun y hy => (hF y hy).trans (h y hy)
      rw [if_pos h1, if_pos h2]
      have hfill : fillF (insert x F) t c = fillF F t (c.update x (t x)) := Finsupp.ext fun y => by
        rw [fillF_apply, fillF_apply, Finsupp.update_apply]
        by_cases hy : y = x
        · subst hy
          simp [hx]
        · by_cases hyF : y ∈ F
          · simp [hyF]
          · simp [hyF, hy]
      rw [hfill]
    · have h1 : ¬ ∀ y ∈ insert x F, c y = s y :=
        fun h1 => h fun y hy => h1 y (Finset.mem_insert_of_mem hy)
      have h2 : ¬ ∀ y ∈ F, (c.update x (t x)) y = s y :=
        fun h2 => h fun y hy => (hF y hy).symm.trans (h2 y hy)
      rw [if_neg h1, if_neg h2]
  · have h1 : ¬ ∀ y ∈ insert x F, c y = s y := fun h1 => hc (h1 x (Finset.mem_insert_self x F))
    rw [if_neg hc, if_neg h1]

/-- The image of every matrix unit of reader A lies in the frozen quasi-local algebra. -/
theorem Phi_matUnit_mem_aux (F : Finset (Site d)) :
    ∀ s t : Site d → Level ℓ,
      Phi d ℓ (ReaderHA.matUnit F (fun y : F => s y) (fun y : F => t y)) ∈
        quasiLocalAlgebra d ℓ := by
  induction F using Finset.induction_on with
  | empty =>
    intro s t
    rw [Phi_matUnit_empty]
    exact one_mem _
  | insert x F hx ih =>
    intro s t
    rw [Phi_matUnit_insert x F hx]
    exact mul_mem (matrixUnit_mem x _ _) (ih s t)

/-- Extend a configuration of `F` by `0` outside `F`. -/
def extF (F : Finset (Site d)) (s : F → ReaderHA.Lbl ℓ) : Site d → Level ℓ :=
  fun y => if h : y ∈ F then s ⟨y, h⟩ else 0

theorem extF_restrict (F : Finset (Site d)) (s : F → ReaderHA.Lbl ℓ) :
    (fun y : F => extF F s y) = s := by
  funext y
  simp [extF, y.2]

theorem Phi_matUnit_mem (F : Finset (Site d)) (s t : F → ReaderHA.Lbl ℓ) :
    Phi d ℓ (ReaderHA.matUnit F s t) ∈ quasiLocalAlgebra d ℓ := by
  have h := Phi_matUnit_mem_aux F (extF F s) (extF F t)
  rwa [extF_restrict, extF_restrict] at h

theorem Phi_localOp_mem (F : Finset (Site d))
    (A : Matrix (F → ReaderHA.Lbl ℓ) (F → ReaderHA.Lbl ℓ) ℂ) :
    Phi d ℓ (ReaderHA.localOp F A) ∈ quasiLocalAlgebra d ℓ := by
  simp only [ReaderHA.localOp, map_sum, map_smul]
  exact sum_mem fun s _ => sum_mem fun t _ => SMulMemClass.smul_mem _ (Phi_matUnit_mem F s t)

/-! ## Single-site operators -/

/-- Configurations of a one-point set are single levels. -/
def singleEquiv (x : Site d) :
    (({x} : Finset (Site d)) → ReaderHA.Lbl ℓ) ≃ Level ℓ where
  toFun s := s ⟨x, Finset.mem_singleton_self x⟩
  invFun a := fun _ => a
  left_inv s := funext fun y => by
    have : y = ⟨x, Finset.mem_singleton_self x⟩ := Subtype.ext (Finset.mem_singleton.mp y.2)
    rw [this]
  right_inv a := rfl

theorem Phi_matUnit_apply' (F : Finset (Site d)) (s t : F → ReaderHA.Lbl ℓ)
    (v : SpinHilbert d ℓ) (c : Configuration d ℓ) :
    Phi d ℓ (ReaderHA.matUnit F s t) v c =
      if (∀ y ∈ F, c y = extF F s y) then v (fillF F (extF F t) c) else 0 := by
  have h := Phi_matUnit_apply F (extF F s) (extF F t) v c
  rwa [extF_restrict, extF_restrict] at h

theorem extF_single (x : Site d) (s : ({x} : Finset (Site d)) → ReaderHA.Lbl ℓ) :
    extF {x} s x = singleEquiv x s := by
  simp [extF, singleEquiv]

theorem Phi_matUnit_single (x : Site d) (s t : ({x} : Finset (Site d)) → ReaderHA.Lbl ℓ) :
    Phi d ℓ (ReaderHA.matUnit {x} s t) =
      matrixUnit d ℓ x (singleEquiv x s) (singleEquiv x t) := by
  ext v c
  rw [Phi_matUnit_apply', matrixUnit_apply, ← extF_single x s, ← extF_single x t]
  by_cases hc : c x = extF {x} s x
  · have h1 : ∀ y ∈ ({x} : Finset (Site d)), c y = extF {x} s y := by
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      exact hc
    have hfill : fillF {x} (extF {x} t) c = c.update x (extF {x} t x) := Finsupp.ext fun y => by
      rw [fillF_apply, Finsupp.update_apply]
      by_cases hy : y = x
      · simp [hy]
      · simp [hy]
    rw [if_pos h1, if_pos hc, hfill]
  · have h1 : ¬ ∀ y ∈ ({x} : Finset (Site d)), c y = extF {x} s y :=
      fun h1 => hc (h1 x (Finset.mem_singleton_self x))
    rw [if_neg h1, if_neg hc]

theorem Phi_siteMat (x : Site d) (M : Matrix (Level ℓ) (Level ℓ) ℂ) :
    Phi d ℓ (ReaderHA.localOp {x} (ReaderHA.siteMat x M)) = siteOp x M := by
  simp only [ReaderHA.localOp, map_sum, map_smul, Phi_matUnit_single]
  unfold siteOp
  refine Fintype.sum_equiv (singleEquiv x) _ _ (fun s => ?_)
  refine Fintype.sum_equiv (singleEquiv x) _ _ (fun t => ?_)
  rfl

theorem coe_siteQL (x : Site d) (M : Matrix (Level ℓ) (Level ℓ) ℂ) :
    ((ReaderHA.siteQL x M : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) =
      ReaderHA.localOp {x} (ReaderHA.siteMat x M) := rfl

theorem Phi_siteQL (x : Site d) (M : Matrix (Level ℓ) (Level ℓ) ℂ) :
    Phi d ℓ (ReaderHA.siteQL x M : ReaderHA.QLT d ℓ) = siteOp x M := Phi_siteMat x M

/-! ## The quasi-local algebras correspond -/

theorem Phi_mem_of_mem {T : ReaderHA.BH d ℓ} (hT : T ∈ ReaderHA.QL d ℓ) :
    Phi d ℓ T ∈ quasiLocalAlgebra d ℓ := by
  let f := (Phi d ℓ).toStarAlgHom
  have h : StarAlgebra.adjoin ℂ (⋃ F : Finset (Site d), Set.range (ReaderHA.localOp (twoS := ℓ) F)) ≤
      (quasiLocalAlgebra d ℓ).comap f := by
    apply StarAlgebra.adjoin_le
    intro S hS
    obtain ⟨F, hF⟩ := Set.mem_iUnion.mp hS
    obtain ⟨A, rfl⟩ := hF
    exact Phi_localOp_mem F A
  have hc : IsClosed ((quasiLocalAlgebra d ℓ).comap f : Set (ReaderHA.BH d ℓ)) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage Phi_isometry.continuous
  exact StarSubalgebra.topologicalClosure_minimal h hc hT

theorem Phi_symm_mem_of_mem {T : SpinOperator d ℓ} (hT : T ∈ quasiLocalAlgebra d ℓ) :
    (Phi d ℓ).symm T ∈ ReaderHA.QL d ℓ := by
  let f := (Phi d ℓ).symm.toStarAlgHom
  have h : StarAlgebra.adjoin ℂ {A | ∃ x a b, A = matrixUnit d ℓ x a b} ≤
      (ReaderHA.QL d ℓ).comap f := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨x, a, b, rfl⟩
    change (Phi d ℓ).symm (matrixUnit d ℓ x a b) ∈ ReaderHA.QL d ℓ
    rw [matrixUnit_eq_siteOp, ← Phi_siteMat, StarAlgEquiv.symm_apply_apply]
    exact ReaderHA.localOp_mem _ _
  have hc : IsClosed ((ReaderHA.QL d ℓ).comap f : Set (SpinOperator d ℓ)) :=
    (StarSubalgebra.isClosed_topologicalClosure _).preimage Phi_symm_isometry.continuous
  exact StarSubalgebra.topologicalClosure_minimal h hc hT

theorem mem_QL_iff (T : ReaderHA.BH d ℓ) :
    T ∈ ReaderHA.QL d ℓ ↔ Phi d ℓ T ∈ quasiLocalAlgebra d ℓ :=
  ⟨Phi_mem_of_mem, fun h => by simpa using Phi_symm_mem_of_mem h⟩

/-- `Phi` maps reader A's quasi-local algebra onto the frozen one. -/
theorem QL_map_Phi :
    (ReaderHA.QL d ℓ).map (Phi d ℓ).toStarAlgHom = quasiLocalAlgebra d ℓ := by
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact Phi_mem_of_mem hS
  · intro hT
    exact ⟨(Phi d ℓ).symm T, Phi_symm_mem_of_mem hT, (Phi d ℓ).apply_symm_apply T⟩

/-- The restriction of `Phi` to the quasi-local algebras. -/
def PsiHom (d ℓ : ℕ) : ReaderHA.QLT d ℓ →⋆ₐ[ℂ] QuasiLocal d ℓ :=
  ((Phi d ℓ).toStarAlgHom.comp (ReaderHA.QL d ℓ).subtype).codRestrict (quasiLocalAlgebra d ℓ)
    (fun A => Phi_mem_of_mem A.property)

def PsiInv (d ℓ : ℕ) : QuasiLocal d ℓ →⋆ₐ[ℂ] ReaderHA.QLT d ℓ :=
  ((Phi d ℓ).symm.toStarAlgHom.comp (quasiLocalAlgebra d ℓ).subtype).codRestrict
    (ReaderHA.QL d ℓ) (fun A => Phi_symm_mem_of_mem A.property)

/-- The star-algebra isomorphism `𝒜_A ≃ 𝒜_frozen`. -/
def Psi (d ℓ : ℕ) : ReaderHA.QLT d ℓ ≃⋆ₐ[ℂ] QuasiLocal d ℓ :=
  StarAlgEquiv.ofStarAlgHom (PsiHom d ℓ) (PsiInv d ℓ)
    (StarAlgHom.ext fun A => Subtype.ext ((Phi d ℓ).symm_apply_apply (A : ReaderHA.BH d ℓ)))
    (StarAlgHom.ext fun A => Subtype.ext ((Phi d ℓ).apply_symm_apply (A : SpinOperator d ℓ)))

theorem coe_Psi (A : ReaderHA.QLT d ℓ) :
    ((Psi d ℓ A : QuasiLocal d ℓ) : SpinOperator d ℓ) = Phi d ℓ (A : ReaderHA.BH d ℓ) := rfl

theorem coe_Psi_symm (A : QuasiLocal d ℓ) :
    (((Psi d ℓ).symm A : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) =
      (Phi d ℓ).symm (A : SpinOperator d ℓ) := rfl

theorem Psi_isometry : Isometry (Psi d ℓ) :=
  AddMonoidHomClass.isometry_of_norm (Psi d ℓ) fun A => Phi_norm (A : ReaderHA.BH d ℓ)

theorem Psi_symm_isometry : Isometry (Psi d ℓ).symm :=
  AddMonoidHomClass.isometry_of_norm (Psi d ℓ).symm fun A => Phi_symm_norm (A : SpinOperator d ℓ)

theorem Psi_mul (a b : ReaderHA.QLT d ℓ) : Psi d ℓ (a * b) = Psi d ℓ a * Psi d ℓ b :=
  Subtype.ext (map_mul (Phi d ℓ) (a : ReaderHA.BH d ℓ) (b : ReaderHA.BH d ℓ))

theorem Psi_add (a b : ReaderHA.QLT d ℓ) : Psi d ℓ (a + b) = Psi d ℓ a + Psi d ℓ b :=
  Subtype.ext (map_add (Phi d ℓ) (a : ReaderHA.BH d ℓ) (b : ReaderHA.BH d ℓ))

theorem Psi_smul (z : ℂ) (a : ReaderHA.QLT d ℓ) : Psi d ℓ (z • a) = z • Psi d ℓ a :=
  Subtype.ext (map_smul (Phi d ℓ) z (a : ReaderHA.BH d ℓ))

theorem Psi_star (a : ReaderHA.QLT d ℓ) : Psi d ℓ (star a) = star (Psi d ℓ a) :=
  Subtype.ext (map_star (Phi d ℓ) (a : ReaderHA.BH d ℓ))

theorem Psi_one : Psi d ℓ 1 = 1 := Subtype.ext (map_one (Phi d ℓ))

theorem Psi_symm_mul (a b : QuasiLocal d ℓ) :
    (Psi d ℓ).symm (a * b) = (Psi d ℓ).symm a * (Psi d ℓ).symm b :=
  Subtype.ext (map_mul (Phi d ℓ).symm (a : SpinOperator d ℓ) (b : SpinOperator d ℓ))

theorem Psi_symm_add (a b : QuasiLocal d ℓ) :
    (Psi d ℓ).symm (a + b) = (Psi d ℓ).symm a + (Psi d ℓ).symm b :=
  Subtype.ext (map_add (Phi d ℓ).symm (a : SpinOperator d ℓ) (b : SpinOperator d ℓ))

theorem Psi_symm_smul (z : ℂ) (a : QuasiLocal d ℓ) :
    (Psi d ℓ).symm (z • a) = z • (Psi d ℓ).symm a :=
  Subtype.ext (map_smul (Phi d ℓ).symm z (a : SpinOperator d ℓ))

theorem Psi_symm_star (a : QuasiLocal d ℓ) : (Psi d ℓ).symm (star a) = star ((Psi d ℓ).symm a) :=
  Subtype.ext (map_star (Phi d ℓ).symm (a : SpinOperator d ℓ))

theorem Psi_symm_one : (Psi d ℓ).symm 1 = 1 := Subtype.ext (map_one (Phi d ℓ).symm)

/-! ## Spin matrices, `S^z_0`, the Hamiltonian -/

theorem Sz_eq : ReaderHA.Sz ℓ = zMat ℓ := rfl

theorem Splus_eq : ReaderHA.Splus ℓ = pMat ℓ := rfl

theorem Sx_eq : ReaderHA.Sx ℓ = (1 / 2 : ℂ) • (pMat ℓ + (pMat ℓ)ᴴ) := by
  rw [one_div]; rfl

theorem Sy_eq : ReaderHA.Sy ℓ = (1 / (2 * Complex.I)) • (pMat ℓ - (pMat ℓ)ᴴ) := by
  rw [one_div]; rfl

theorem Psi_Sz0 : Psi d ℓ (ReaderHA.Sz0 d ℓ) = spinZ d ℓ 0 := by
  apply Subtype.ext
  rw [coe_Psi, spinZ_eq]
  exact Phi_siteQL 0 (ReaderHA.Sz ℓ)

theorem coe_sum_QL {ι : Type*} (s : Finset ι) (f : ι → ReaderHA.QLT d ℓ) :
    ((∑ i ∈ s, f i : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) = ∑ i ∈ s, (f i : ReaderHA.BH d ℓ) :=
  map_sum (ReaderHA.QL d ℓ).subtype f s

/-- Reader A's edge summand. -/
def edgeTerm (ℓ : ℕ) (x y : Site d) : SpinOperator d ℓ :=
  ∑ a : Fin 3, siteOp x (ReaderHA.spinComp ℓ a) * siteOp y (ReaderHA.spinComp ℓ a)

theorem edgeTerm_symm (x y : Site d) : edgeTerm ℓ x y = edgeTerm ℓ y x := by
  by_cases h : x = y
  · rw [h]
  · exact Finset.sum_congr rfl fun a _ => (siteOp_commute h _ _).eq

theorem edgeTerm_eq (x y : Site d) :
    edgeTerm ℓ x y =
      (spinX d ℓ x : SpinOperator d ℓ) * spinX d ℓ y + (spinY d ℓ x : SpinOperator d ℓ) * spinY d ℓ y +
        (spinZ d ℓ x : SpinOperator d ℓ) * spinZ d ℓ y := by
  rw [edgeTerm, Fin.sum_univ_three, spinX_eq, spinX_eq, spinY_eq, spinY_eq, spinZ_eq, spinZ_eq,
    ← Sx_eq, ← Sy_eq, ← Sz_eq]
  rfl

theorem Psi_ham (Λ : Finset (Site d)) : Psi d ℓ (ReaderHA.ham Λ) = hamiltonian d ℓ Λ := by
  apply Subtype.ext
  rw [coe_Psi, ReaderHA.ham, hamiltonian, NegMemClass.coe_neg, NegMemClass.coe_neg, coe_sum_QL,
    coe_sum_quasiLocal, map_neg, map_sum]
  congr 1
  have h1 : ∀ e : Sym2 (Site d),
      Phi d ℓ (((∑ a : Fin 3, ReaderHA.siteQL (Quot.out e).1 (ReaderHA.spinComp ℓ a) *
        ReaderHA.siteQL (Quot.out e).2 (ReaderHA.spinComp ℓ a) : ReaderHA.QLT d ℓ)) :
          ReaderHA.BH d ℓ) = edgeTerm ℓ (Quot.out e).1 (Quot.out e).2 := by
    intro e
    rw [coe_sum_QL, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MulMemClass.coe_mul, map_mul, Phi_siteQL, Phi_siteQL]
  have h2 : ∀ p : Site d × Site d,
      ((spinX d ℓ p.1 * spinX d ℓ p.2 + spinY d ℓ p.1 * spinY d ℓ p.2 +
        spinZ d ℓ p.1 * spinZ d ℓ p.2 : QuasiLocal d ℓ) : SpinOperator d ℓ) =
        edgeTerm ℓ p.1 p.2 := by
    intro p
    rw [edgeTerm_eq]
    rfl
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun p _ => h2 p]
  exact (sum_volumeEdges_eq_A (fun x y => edgeTerm ℓ x y) edgeTerm_symm Λ).symm

/-! ## Dynamics -/

theorem coe_exp_QL (A : ReaderHA.QLT d ℓ) :
    ((NormedSpace.exp A : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) =
      NormedSpace.exp (A : ReaderHA.BH d ℓ) :=
  haveI : CompleteSpace (ReaderHA.QLT d ℓ) :=
    (StarSubalgebra.isClosed_topologicalClosure _).completeSpace_coe
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ReaderHA.QL d ℓ).subtype continuous_subtype_val A
    ((NormedSpace.expSeries_radius_eq_top ℂ (ReaderHA.QLT d ℓ)).symm ▸ edist_lt_top _ _)

theorem Phi_exp (T : ReaderHA.BH d ℓ) :
    Phi d ℓ (NormedSpace.exp T) = NormedSpace.exp (Phi d ℓ T) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (Phi d ℓ) Phi_isometry.continuous T
    ((NormedSpace.expSeries_radius_eq_top ℂ (ReaderHA.BH d ℓ)).symm ▸ edist_lt_top _ _)

theorem Psi_tauLoc (Λ : Finset (Site d)) (t : ℝ) (A : ReaderHA.QLT d ℓ) :
    Psi d ℓ (ReaderHA.tauLoc Λ t A) = finiteDynamics d ℓ Λ t (Psi d ℓ A) := by
  apply Subtype.ext
  rw [coe_finiteDynamics, coe_Psi]
  have e1 : ((ReaderHA.tauLoc Λ t A : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) =
      NormedSpace.exp (((t : ℂ) * Complex.I) •
          ((ReaderHA.ham (twoS := ℓ) Λ : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ)) *
        (A : ReaderHA.BH d ℓ) *
        NormedSpace.exp ((-((t : ℂ) * Complex.I)) •
          ((ReaderHA.ham (twoS := ℓ) Λ : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ)) := by
    rw [ReaderHA.tauLoc, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_exp_QL, coe_exp_QL]
    rfl
  have e2 : Phi d ℓ ((ReaderHA.ham (twoS := ℓ) Λ : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) =
      (hamiltonian d ℓ Λ : SpinOperator d ℓ) := by
    rw [← coe_Psi, Psi_ham]
  rw [e1, map_mul, map_mul, Phi_exp, Phi_exp, map_smul, map_smul, e2, ← coe_Psi,
    mul_comm (t : ℂ) Complex.I]
  congr 2
  exact neg_smul (Complex.I * (t : ℂ)) ((hamiltonian d ℓ Λ : QuasiLocal d ℓ) : SpinOperator d ℓ)

theorem Psi_tau (hconv : DynamicsConverges d ℓ) (t : ℝ) (A : ReaderHA.QLT d ℓ) :
    Psi d ℓ (ReaderHA.tau t A) = dynamics d ℓ t (Psi d ℓ A) := by
  have h1 : Tendsto (fun n : ℕ => Psi d ℓ (ReaderHA.tauLoc (ReaderHA.box d n) t A)) atTop
      (𝓝 (dynamics d ℓ t (Psi d ℓ A))) := by
    simp only [Psi_tauLoc, box_eq_A]
    exact hconv t (Psi d ℓ A)
  have h2 : Tendsto (fun n : ℕ => ReaderHA.tauLoc (ReaderHA.box d n) t A) atTop
      (𝓝 ((Psi d ℓ).symm (dynamics d ℓ t (Psi d ℓ A)))) := by
    have := (Psi_symm_isometry.continuous.tendsto _).comp h1
    simpa [Function.comp_def] using this
  have h3 : ReaderHA.tau t A = (Psi d ℓ).symm (dynamics d ℓ t (Psi d ℓ A)) := h2.limUnder_eq
  rw [h3, StarAlgEquiv.apply_symm_apply]

theorem Psi_symm_dynamics (hconv : DynamicsConverges d ℓ) (t : ℝ) (B : QuasiLocal d ℓ) :
    (Psi d ℓ).symm (dynamics d ℓ t B) = ReaderHA.tau t ((Psi d ℓ).symm B) := by
  rw [(Psi d ℓ).symm_apply_eq, Psi_tau hconv, StarAlgEquiv.apply_symm_apply]

/-! ## Translations: reader A's `U_x · U_x⁻¹` is the frozen `translation d ℓ x` -/

theorem Phi_transl (x : Site d) (T : ReaderHA.BH d ℓ) :
    Phi d ℓ (ReaderHA.Uop x * T * ReaderHA.Uinv x) =
      operatorRelabel d ℓ (Equiv.addLeft x) (Phi d ℓ T) := by
  ext v c
  have h1 : ReaderHA.Uinv x ((U d ℓ).symm v) =
      (U d ℓ).symm ((l2Reindex (Finsupp.equivCongrLeft (Equiv.addLeft x))).symm v) := by
    ext σ
    change v (confEquiv d ℓ ((ReaderHA.shiftConf x).symm σ)) =
      v (Finsupp.equivCongrLeft (Equiv.addLeft x) (confEquiv d ℓ σ))
    have hc : confEquiv d ℓ ((ReaderHA.shiftConf x).symm σ) =
        Finsupp.equivCongrLeft (Equiv.addLeft x) (confEquiv d ℓ σ) := Finsupp.ext fun y => by
      show σ.1 (y + -x) = σ.1 (-x + y)
      exact congrArg (fun z => σ.1 z) (add_comm y (-x))
    rw [hc]
  have h2 : ReaderHA.shiftConf x ((confEquiv d ℓ).symm c) =
      (confEquiv d ℓ).symm ((Finsupp.equivCongrLeft (Equiv.addLeft x)).symm c) := by
    apply Subtype.ext
    funext y
    show c (y + x) = c (x + y)
    exact congrArg (fun z => c z) (add_comm y x)
  change T (ReaderHA.Uinv x ((U d ℓ).symm v)) (ReaderHA.shiftConf x ((confEquiv d ℓ).symm c)) =
    T ((U d ℓ).symm ((l2Reindex (Finsupp.equivCongrLeft (Equiv.addLeft x))).symm v))
      ((confEquiv d ℓ).symm ((Finsupp.equivCongrLeft (Equiv.addLeft x)).symm c))
  rw [h1, h2]

theorem Psi_transl (x : Site d) (A B : ReaderHA.QLT d ℓ)
    (hB : (B : ReaderHA.BH d ℓ) = ReaderHA.Uop x * (A : ReaderHA.BH d ℓ) * ReaderHA.Uinv x) :
    Psi d ℓ B = translation d ℓ x (Psi d ℓ A) := by
  apply Subtype.ext
  rw [coe_Psi, hB, Phi_transl, translation_coe, coe_Psi]

theorem Psi_symm_translation (x : Site d) (A : QuasiLocal d ℓ) :
    (((Psi d ℓ).symm (translation d ℓ x A) : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) =
      ReaderHA.Uop x * (((Psi d ℓ).symm A : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) *
        ReaderHA.Uinv x := by
  have h : Phi d ℓ (ReaderHA.Uop x * (((Psi d ℓ).symm A : ReaderHA.QLT d ℓ) : ReaderHA.BH d ℓ) *
      ReaderHA.Uinv x) = Phi d ℓ (((Psi d ℓ).symm (translation d ℓ x A) : ReaderHA.QLT d ℓ) :
        ReaderHA.BH d ℓ) := by
    rw [Phi_transl, ← coe_Psi, ← coe_Psi, StarAlgEquiv.apply_symm_apply,
      StarAlgEquiv.apply_symm_apply, translation_coe]
  exact ((Phi d ℓ).injective h).symm

/-! ## Boxes -/

theorem isBox_box (n : ℕ) : ReaderHA.IsBox (ReaderHA.box d n) :=
  ⟨fun _ => -(n : ℤ), fun _ => (n : ℤ), rfl⟩

theorem box_mono : Monotone (fun n : ℕ => ReaderHA.box d n) := by
  intro m n hmn x hx
  simp only [ReaderHA.box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
  obtain ⟨h1, h2⟩ := hx i
  exact ⟨by linarith, by linarith⟩

theorem box_exhaust (x : Site d) : ∃ n, x ∈ ReaderHA.box d n := by
  refine ⟨∑ i, (x i).natAbs, ?_⟩
  simp only [ReaderHA.box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hle : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h : (((x i).natAbs : ℕ) : ℤ) ≤ ((∑ j, (x j).natAbs : ℕ) : ℤ) := by exact_mod_cast hle
  rw [Int.natCast_natAbs] at h
  exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩

/-! ## Functionals -/

/-- Pull a frozen functional back to reader A's algebra. -/
def pullA (f : QuasiLocal d ℓ →L[ℂ] ℂ) : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ where
  toFun a := f (Psi d ℓ a)
  map_add' a b := by rw [Psi_add, map_add]
  map_smul' c a := by rw [Psi_smul, map_smul]; rfl

theorem pullA_apply (f : QuasiLocal d ℓ →L[ℂ] ℂ) (a : ReaderHA.QLT d ℓ) :
    pullA f a = f (Psi d ℓ a) := rfl

/-- Push a functional on reader A's algebra to the frozen one. -/
def pushA (g : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ) : QuasiLocal d ℓ →ₗ[ℂ] ℂ where
  toFun a := g ((Psi d ℓ).symm a)
  map_add' a b := by rw [Psi_symm_add, map_add]
  map_smul' c a := by rw [Psi_symm_smul, map_smul]; rfl

theorem pushA_apply (g : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ) (a : QuasiLocal d ℓ) :
    pushA g a = g ((Psi d ℓ).symm a) := rfl

theorem le_iff_re_im (r : ℝ) (z : ℂ) : ((r : ℂ) ≤ z) ↔ (z.im = 0 ∧ r ≤ z.re) := by
  rw [Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩

theorem spinS_div_four (ℓ : ℕ) : ReaderHA.spinS ℓ / 4 = (ℓ : ℝ) / 8 := by
  rw [ReaderHA.spinS]; ring

/-! ## Transport of states -/

theorem pullA_isState (ω : State d ℓ) : ReaderHA.IsState (pullA ω.functional) := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [pullA_apply, Psi_mul, Psi_star]
    exact (pos_iff _).mp (ω.positive _)
  · rw [pullA_apply, Psi_one]
    exact ω.normalized

theorem pullA_translInv (ω : State d ℓ) (hTI : TranslationInvariant ω) :
    ReaderHA.IsTranslInv (pullA ω.functional) := by
  intro x A B hB
  rw [pullA_apply, pullA_apply, Psi_transl x A B hB]
  exact hTI x _

theorem pullA_KMS (β : ℝ) (ω : State d ℓ) (hconv : DynamicsConverges d ℓ) (hKMS : IsKMS β ω) :
    ReaderHA.IsKMS β (pullA ω.functional) := by
  intro A B
  obtain ⟨F, hc, hdiff, ⟨C, hC⟩, h1, h2⟩ := hKMS.2 (Psi d ℓ A) (Psi d ℓ B)
  refine ⟨F, ⟨C, fun z hz => hC z hz.1 hz.2⟩, hc, hdiff, fun t => ⟨?_, ?_⟩⟩
  · rw [h1, pullA_apply, Psi_mul, Psi_tau hconv]
  · rw [mul_comm (β : ℂ) Complex.I, h2, pullA_apply, Psi_mul, Psi_tau hconv]

theorem pullA_mag (ω : State d ℓ) (him : (ω.functional (spinZ d ℓ 0)).im = 0)
    (hre : (ℓ : ℝ) / 8 ≤ (ω.functional (spinZ d ℓ 0)).re) :
    (((ReaderHA.spinS ℓ / 4 : ℝ)) : ℂ) ≤ pullA ω.functional (ReaderHA.Sz0 d ℓ) := by
  rw [pullA_apply, Psi_Sz0, le_iff_re_im, spinS_div_four]
  exact ⟨him, hre⟩

theorem pushA_pos (ω : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ ω (star a * a))
    (a : QuasiLocal d ℓ) : 0 ≤ pushA ω (star a * a) := by
  rw [pushA_apply, Psi_symm_mul, Psi_symm_star]
  exact hpos _

/-- Reader A's state as a frozen `State`. -/
def pushState (ω : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ) (hω : ReaderHA.IsState ω) : State d ℓ where
  functional := ⟨pushA ω, continuous_of_pos (pushA ω) (pushA_pos ω hω.1)⟩
  normalized := by
    show pushA ω 1 = 1
    rw [pushA_apply, Psi_symm_one]
    exact hω.2
  positive a := (pos_iff _).mpr (pushA_pos ω hω.1 a)

theorem pushState_apply (ω : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ) (hω : ReaderHA.IsState ω)
    (a : QuasiLocal d ℓ) : (pushState ω hω).functional a = ω ((Psi d ℓ).symm a) := rfl

theorem pushState_translInv (ω : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ) (hω : ReaderHA.IsState ω)
    (hTI : ReaderHA.IsTranslInv ω) : TranslationInvariant (pushState ω hω) := by
  intro x A
  rw [pushState_apply, pushState_apply]
  exact hTI x ((Psi d ℓ).symm A) _ (Psi_symm_translation x A)

theorem pushState_KMS (β : ℝ) (hβ : 0 < β) (ω : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ)
    (hω : ReaderHA.IsState ω) (hconv : DynamicsConverges d ℓ) (hKMS : ReaderHA.IsKMS β ω) :
    IsKMS β (pushState ω hω) := by
  refine ⟨hβ, fun A B => ?_⟩
  obtain ⟨F, ⟨M, hM⟩, hc, hdiff, hF⟩ := hKMS ((Psi d ℓ).symm A) ((Psi d ℓ).symm B)
  refine ⟨F, hc, hdiff, ⟨M, fun z h0 h1 => hM z ⟨h0, h1⟩⟩, fun t => ?_, fun t => ?_⟩
  · rw [(hF t).1, pushState_apply, Psi_symm_mul, Psi_symm_dynamics hconv]
  · rw [mul_comm Complex.I (β : ℂ), (hF t).2, pushState_apply, Psi_symm_mul,
      Psi_symm_dynamics hconv]

theorem pushState_mag (ω : ReaderHA.QLT d ℓ →ₗ[ℂ] ℂ) (hω : ReaderHA.IsState ω)
    (hmag : (((ReaderHA.spinS ℓ / 4 : ℝ)) : ℂ) ≤ ω (ReaderHA.Sz0 d ℓ)) :
    ((pushState ω hω).functional (spinZ d ℓ 0)).im = 0 ∧
      (ℓ : ℝ) / 8 ≤ ((pushState ω hω).functional (spinZ d ℓ 0)).re := by
  have hz0 : (Psi d ℓ).symm (spinZ d ℓ 0) = ReaderHA.Sz0 d ℓ := by
    rw [(Psi d ℓ).symm_apply_eq, Psi_Sz0]
  rw [pushState_apply, hz0]
  rw [le_iff_re_im, spinS_div_four] at hmag
  exact hmag

/-! ## Dynamics along boxes -/

theorem tendsto_of_conv (hconv : DynamicsConverges d ℓ) (t : ℝ) (A : ReaderHA.QLT d ℓ) :
    Tendsto (fun n : ℕ => ReaderHA.tauLoc (ReaderHA.box d n) t A) atTop (𝓝 (ReaderHA.tau t A)) := by
  have h1 : Tendsto (fun n : ℕ => Psi d ℓ (ReaderHA.tauLoc (ReaderHA.box d n) t A)) atTop
      (𝓝 (Psi d ℓ (ReaderHA.tau t A))) := by
    have h := hconv t (Psi d ℓ A)
    rw [← Psi_tau hconv] at h
    refine h.congr fun n => ?_
    rw [Psi_tauLoc]
    rfl
  have h2 := (Psi_symm_isometry.continuous.tendsto _).comp h1
  refine h2.congr' (Eventually.of_forall fun n => ?_) |>.trans_eq ?_
  · exact (Psi d ℓ).symm_apply_apply _
  · rw [StarAlgEquiv.symm_apply_apply]

theorem conv_of_boxes (h : ∀ (t : ℝ) (A : ReaderHA.QLT d ℓ), ∃ L : ReaderHA.QLT d ℓ,
      Tendsto (fun n => ReaderHA.tauLoc (ReaderHA.box d n) t A) atTop (𝓝 L)) :
    DynamicsConverges d ℓ := by
  intro t A
  obtain ⟨L, hL⟩ := h t ((Psi d ℓ).symm A)
  have h1 : Tendsto (fun n : ℕ => finiteDynamics d ℓ (box d n) t A) atTop (𝓝 (Psi d ℓ L)) := by
    refine ((Psi_isometry.continuous.tendsto _).comp hL).congr fun n => ?_
    show Psi d ℓ (ReaderHA.tauLoc (ReaderHA.box d n) t ((Psi d ℓ).symm A)) = _
    rw [Psi_tauLoc, StarAlgEquiv.apply_symm_apply]
    rfl
  have h2 : dynamics d ℓ t A = Psi d ℓ L := h1.limUnder_eq
  rw [h2]
  exact h1

/-! ## Main theorems -/

/-- The frozen statement implies reader A's main statement. -/
theorem A_of_frozen : FrozenMain → A_main_Stmt := by
  intro H d hd ℓ hℓ
  obtain ⟨hconv, β₀, hβ₀, hβ⟩ := H d ℓ hd hℓ
  refine ⟨β₀, hβ₀, fun β hβ' => ?_⟩
  obtain ⟨ω, hTI, hKMS, him, hre⟩ := hβ β hβ'
  exact ⟨pullA ω.functional, pullA_isState ω, pullA_translInv ω hTI, pullA_KMS β ω hconv hKMS,
    pullA_mag ω him hre⟩

/-- Under the frozen statement, reader A's local dynamics converges along the boxes (to `tau`). -/
theorem A_dynBoxes_of_frozen : FrozenMain → A_dynBoxes_Stmt := fun H d ℓ hd hℓ t A =>
  ⟨_, tendsto_of_conv (H d ℓ hd hℓ).1 t A⟩

/-- Reader A's main statement plus convergence along the boxes implies the frozen statement. -/
theorem frozen_of_A_boxes : A_main_Stmt → A_dynBoxes_Stmt → FrozenMain := by
  intro HA HD d ℓ hd hℓ
  have hconv : DynamicsConverges d ℓ := conv_of_boxes (HD d ℓ hd hℓ)
  obtain ⟨β₀, hβ₀, hβ⟩ := HA d hd ℓ hℓ
  refine ⟨hconv, β₀, hβ₀, fun β hβ' => ?_⟩
  obtain ⟨ω, hω, hTI, hKMS, hmag⟩ := hβ β hβ'
  exact ⟨pushState ω hω, pushState_translInv ω hω hTI,
    pushState_KMS β (lt_of_lt_of_le hβ₀ hβ') ω hω hconv hKMS, pushState_mag ω hω hmag⟩

/-- Reader A's main statement plus reader A's `reading_dynamics` implies the frozen statement
(only the box case of the first conjunct of `reading_dynamics`, for `d ≥ 3`, `twoS ≥ 1`, is used). -/
theorem frozen_of_A : A_main_Stmt → A_dyn_Stmt → FrozenMain := fun HA HD =>
  frozen_of_A_boxes HA fun d ℓ _ _ t A =>
    ⟨_, (HD d ℓ).1 (fun n => ReaderHA.box d n) (fun n => isBox_box n) box_mono box_exhaust t A⟩

/-- Exact equivalence: the frozen statement is reader A's main statement together with box convergence. -/
theorem frozen_iff_A : FrozenMain ↔ A_main_Stmt ∧ A_dynBoxes_Stmt :=
  ⟨fun H => ⟨A_of_frozen H, A_dynBoxes_of_frozen H⟩, fun H => frozen_of_A_boxes H.1 H.2⟩

end

end ClosureH

#print axioms ClosureH.Phi_siteMat
#print axioms ClosureH.QL_map_Phi
#print axioms ClosureH.Psi_ham
#print axioms ClosureH.Psi_Sz0
#print axioms ClosureH.Psi_tauLoc
#print axioms ClosureH.Psi_tau
#print axioms ClosureH.Phi_transl
#print axioms ClosureH.A_of_frozen
#print axioms ClosureH.A_dynBoxes_of_frozen
#print axioms ClosureH.frozen_of_A_boxes
#print axioms ClosureH.frozen_of_A
#print axioms ClosureH.frozen_iff_A
