import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Readings.Heisenberg
import Closure.HL.HFrozen
import Closure.HL.HBasic
import Closure.HL.HStates
import Closure.HL.HEdges

/-!
# Closure.HClosureB (O157 closure, run 2026-12-09T0828Z): reader B against the frozen statement

Reader B builds the same Hilbert space as the frozen file (`ReaderHB.HS d ℓ` and `SpinHilbert d ℓ` are both
`lp (fun _ : Site d →₀ Fin (ℓ + 1) => ℂ) 2`), so the bridge is an identity on operators:
`elemOp = matrixUnit`, `siteCLM = siteOp`, `QLAlg = quasiLocalAlgebra`, `ham Λ = ↑(hamiltonian Λ)`,
`evolveFin = ↑ ∘ finiteDynamics`, `shiftOp x * A * shiftOp (-x) = operatorRelabel (Equiv.addLeft x) A`
(= the frozen `translation`), and, when the frozen `DynamicsConverges d ℓ` holds, `tau t = dynamics t`.
The two subtypes `ReaderHB.QL d ℓ` and `QuasiLocal d ℓ` are transported by `toF` / `ofF` (identity on
the underlying operator).

Results:
* `B_translation_proved`: reader B's `reading_translation` holds outright.
* `B_of_frozen : FrozenMain → B_main_Stmt`.
* `frozen_of_B_boxes`: `B_main_Stmt` plus reader B's dynamics statement restricted to the box sequence
  (and only for `3 ≤ d`, `1 ≤ ℓ`) gives `FrozenMain`; `frozen_of_B` is the form with the full
  `reading_dynamics` statement, derived from it.
* `B_dyn_boxes_of_frozen`: the frozen statement gives reader B's dynamics statement along boxes.

The statements `B_main_Stmt`, `B_dyn_Stmt`, `B_transl_Stmt` are copied from the reading; a metaprogram
below checks that each is the type of the corresponding reading theorem up to reducible defeq (it reads
the theorem's type only; the theorems are never applied).

Notes for later workers. (1) Never let the kernel compare a `ReaderHB.QL` element with a `QuasiLocal` one by
unfolding `toF`/`ofF` (`rfl`, `change`, `exact` across the two subtypes): the kernel then compares the
predicates `· ∈ ReaderHB.QLAlg d ℓ` and `· ∈ quasiLocalAlgebra d ℓ` (equal only propositionally) and hits a
deterministic timeout. Rewrite with `coe_toF`, `coe_ofF`, `toF_mul`, ... instead (proved once for opaque
star subalgebras in `Transport`). (2) `set ... with` on operator expressions led to a `whnf` timeout in
`B_ham_eq`; named definitions (`xMat`, `yMat`, `bond`) avoid it. (3) Proof facts: the relation between
reader B's KMS/states and the frozen ones needs no analysis beyond `continuous_of_pos` (reader B's states
are only linear; positivity gives continuity) and `im_of_selfAdjoint` (the frozen theorem also asserts
`im ω(S^z_0) = 0`, which reader B leaves implicit).
-/

namespace ClosureH

/-! ## Reader B's statements, copied from the reading -/

section Statements

open ReaderHB
open scoped ENNReal ComplexOrder
open Filter Topology

/-- Reader B's `reading_main`. -/
def B_main_Stmt : Prop := ∀ d : ℕ, 3 ≤ d → ∀ twoS : ℕ, 1 ≤ twoS →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ ω : QL d twoS →ₗ[ℂ] ℂ, IsState d twoS ω ∧ IsKMS d twoS β ω ∧ IsTransInv d twoS ω ∧
        Sval twoS / 4 ≤ (ω (Sz0 d twoS)).re

/-- Reader B's `reading_dynamics`. -/
def B_dyn_Stmt (d twoS : ℕ) (t : ℝ) (A : QL d twoS) : Prop :=
    ∃ C : QL d twoS, ∀ Λ : ℕ → Finset (Site d), Monotone Λ → (∀ x, ∃ k, x ∈ Λ k) →
      Tendsto (fun k : ℕ => evolveFin d twoS (Λ k) t (A : HS d twoS →L[ℂ] HS d twoS)) atTop
        (𝓝 (C : HS d twoS →L[ℂ] HS d twoS))

/-- Reader B's `reading_translation`. -/
def B_transl_Stmt (d twoS : ℕ) (x : Site d) (A : QL d twoS) : Prop :=
    ∃ C : QL d twoS, (C : HS d twoS →L[ℂ] HS d twoS) =
      shiftOp d twoS x * (A : HS d twoS →L[ℂ] HS d twoS) * shiftOp d twoS (-x)

/-- Reader B's `reading_dynamics` restricted to the box sequence `Λ k = box d k` (the sequence its `tau`
uses). -/
def B_dynBox_Stmt (d twoS : ℕ) (t : ℝ) (A : QL d twoS) : Prop :=
    ∃ C : QL d twoS,
      Tendsto (fun k : ℕ => evolveFin d twoS (box d k) t (A : HS d twoS →L[ℂ] HS d twoS)) atTop
        (𝓝 (C : HS d twoS →L[ℂ] HS d twoS))

end Statements

/- Faithfulness check of the copies: each `def` body is, after instantiating the parameters, the type of the
reading theorem up to `isDefEq` at reducible transparency (no definition is unfolded; the only difference
from syntactic equality is an auxiliary proof term `B_main_Stmt._proof_1` versus the inline proof of
`1 ≤ 2` in the `lp` instance, equal by proof irrelevance). Only `getConstInfo` is used: no proof term
of a reading theorem is referenced by any declaration. -/
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let check (thm stmt : Name) : MetaM Unit := do
    let ty := (← getConstInfo thm).type
    let v := (← getConstInfo stmt).value!
    lambdaTelescope v fun xs rhs => do
      let body ← instantiateForall ty xs
      unless ← withReducible (isDefEq body rhs) do
        throwError "copy of {thm} differs:\n{body}\nvs\n{rhs}"
  check ``ReaderHB.reading_main ``ClosureH.B_main_Stmt
  check ``ReaderHB.reading_dynamics ``ClosureH.B_dyn_Stmt
  check ``ReaderHB.reading_translation ``ClosureH.B_transl_Stmt

open OAI.Heisenberg
open Filter Topology
open scoped ComplexOrder Matrix

noncomputable section

variable {d ℓ : ℕ}

/-! ## Operators: reader B's single-site operators are the frozen ones -/

theorem B_pc_apply {α : Type*} (P : α → Prop) [DecidablePred P] (u : α → α)
    (hu : ∀ a b, P a → P b → u a = u b → a = b) (ψ : lp (fun _ : α => ℂ) 2) (a : α) :
    ReaderHB.pc P u hu ψ a = if P a then ψ (u a) else 0 := rfl

theorem B_elemOp_eq (x : Site d) (i j : Level ℓ) :
    ReaderHB.elemOp d ℓ x i j = matrixUnit d ℓ x i j := by
  ext v c
  rw [matrixUnit_apply]
  simp only [ReaderHB.elemOp, B_pc_apply]

theorem B_siteCLM_eq (x : Site d) (M : Matrix (Level ℓ) (Level ℓ) ℂ) :
    ReaderHB.siteCLM d ℓ x M = siteOp x M := by
  simp only [ReaderHB.siteCLM, siteOp, B_elemOp_eq]

theorem B_QL_eq : ReaderHB.QLAlg d ℓ = quasiLocalAlgebra d ℓ := by
  have h : (fun p : Site d × Matrix (Level ℓ) (Level ℓ) ℂ => ReaderHB.siteCLM d ℓ p.1 p.2) =
      fun p => siteOp p.1 p.2 := funext fun p => B_siteCLM_eq p.1 p.2
  rw [ReaderHB.QLAlg, ReaderHB.siteGens, h, quasiLocal_eq_siteOps]

/-! ### Transport between two equal star subalgebras

Kernel note: `toF` and `ofF` must not be unfolded by the kernel against terms of the other subtype (it would
compare the predicates `· ∈ ReaderHB.QLAlg d ℓ` and `· ∈ quasiLocalAlgebra d ℓ`, which are equal only
propositionally, and times out unfolding both). The `rfl` lemmas are therefore proved once for opaque
`S T` (where that comparison fails at once) and only instantiated; later proofs rewrite with them instead
of relying on definitional unfolding. -/

section Transport

variable {E : Type*} [Semiring E] [StarRing E] [Algebra ℂ E] [StarModule ℂ E]

/-- Identity transport between two equal star subalgebras. -/
def trSub (S T : StarSubalgebra ℂ E) (h : S = T) (A : S) : T := ⟨A.1, h ▸ A.2⟩

variable (S T : StarSubalgebra ℂ E) (h : S = T)

theorem coe_trSub (A : S) : ((trSub S T h A : T) : E) = (A : E) := rfl
theorem trSub_trSub (A : T) : trSub S T h (trSub T S h.symm A) = A := rfl
theorem trSub_mul (A B : S) : trSub S T h (A * B) = trSub S T h A * trSub S T h B := rfl
theorem trSub_star (A : S) : trSub S T h (star A) = star (trSub S T h A) := rfl
theorem trSub_one : trSub S T h 1 = 1 := rfl
theorem trSub_add (A B : S) : trSub S T h (A + B) = trSub S T h A + trSub S T h B := rfl
theorem trSub_smul (c : ℂ) (A : S) : trSub S T h (c • A) = c • trSub S T h A := rfl

end Transport

/-- Reader B's algebra element as a frozen one (same operator). -/
def toF (A : ReaderHB.QL d ℓ) : QuasiLocal d ℓ := trSub _ _ B_QL_eq A

/-- A frozen algebra element as reader B's one (same operator). -/
def ofF (A : QuasiLocal d ℓ) : ReaderHB.QL d ℓ := trSub _ _ B_QL_eq.symm A

theorem coe_toF (A : ReaderHB.QL d ℓ) :
    ((toF A : QuasiLocal d ℓ) : SpinOperator d ℓ) = (A : SpinOperator d ℓ) := coe_trSub _ _ _ A
theorem coe_ofF (A : QuasiLocal d ℓ) :
    ((ofF A : ReaderHB.QL d ℓ) : SpinOperator d ℓ) = (A : SpinOperator d ℓ) := coe_trSub _ _ _ A
theorem toF_ofF (A : QuasiLocal d ℓ) : toF (ofF A) = A := trSub_trSub _ _ _ A
theorem ofF_toF (A : ReaderHB.QL d ℓ) : ofF (toF A) = A := trSub_trSub _ _ _ A
theorem toF_mul (A B : ReaderHB.QL d ℓ) : toF (A * B) = toF A * toF B := trSub_mul _ _ _ A B
theorem toF_star (A : ReaderHB.QL d ℓ) : toF (star A) = star (toF A) := trSub_star _ _ _ A
theorem toF_one : toF (1 : ReaderHB.QL d ℓ) = 1 := trSub_one _ _ _
theorem toF_add (A B : ReaderHB.QL d ℓ) : toF (A + B) = toF A + toF B := trSub_add _ _ _ A B
theorem toF_smul (c : ℂ) (A : ReaderHB.QL d ℓ) : toF (c • A) = c • toF A := trSub_smul _ _ _ c A
theorem ofF_mul (A B : QuasiLocal d ℓ) : ofF (A * B) = ofF A * ofF B := trSub_mul _ _ _ A B
theorem ofF_star (A : QuasiLocal d ℓ) : ofF (star A) = star (ofF A) := trSub_star _ _ _ A
theorem ofF_one : ofF (1 : QuasiLocal d ℓ) = 1 := trSub_one _ _ _
theorem ofF_add (A B : QuasiLocal d ℓ) : ofF (A + B) = ofF A + ofF B := trSub_add _ _ _ A B
theorem ofF_smul (c : ℂ) (A : QuasiLocal d ℓ) : ofF (c • A) = c • ofF A := trSub_smul _ _ _ c A

/-! ## Spin matrices -/

theorem B_Sz_eq : ReaderHB.Sz ℓ = zMat ℓ := by
  unfold ReaderHB.Sz zMat ReaderHB.mval magneticLevel ReaderHB.Sval
  rfl

theorem B_Sp_eq : ReaderHB.Sp ℓ = pMat ℓ := by
  unfold ReaderHB.Sp pMat ReaderHB.mval magneticLevel ReaderHB.Sval
  rfl

theorem B_Sx_eq : ReaderHB.Sx ℓ = (1 / 2 : ℂ) • (pMat ℓ + (pMat ℓ)ᴴ) := by
  rw [ReaderHB.Sx, ReaderHB.Sm, B_Sp_eq]

theorem B_Sy_eq : ReaderHB.Sy ℓ = (1 / (2 * Complex.I)) • (pMat ℓ - (pMat ℓ)ᴴ) := by
  rw [ReaderHB.Sy, ReaderHB.Sm, B_Sp_eq]

theorem B_Sz0_eq : toF (ReaderHB.Sz0 d ℓ) = spinZ d ℓ 0 := by
  apply Subtype.ext
  rw [coe_toF]
  change ReaderHB.siteCLM d ℓ 0 (ReaderHB.Sz ℓ) = (spinZ d ℓ 0 : SpinOperator d ℓ)
  rw [B_siteCLM_eq, B_Sz_eq, spinZ_eq]

theorem spinZ_isSelfAdjoint (x : Site d) : IsSelfAdjoint (spinZ d ℓ x) := by
  apply Subtype.ext
  change star (spinZ d ℓ x : SpinOperator d ℓ) = (spinZ d ℓ x : SpinOperator d ℓ)
  rw [spinZ_eq, star_siteOp]
  congr 1
  unfold zMat
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  simp

/-! ## The Hamiltonian and the finite-volume dynamics -/

/-- The `S^x` matrix. -/
def xMat (ℓ : ℕ) : Matrix (Level ℓ) (Level ℓ) ℂ := (1 / 2 : ℂ) • (pMat ℓ + (pMat ℓ)ᴴ)

/-- The `S^y` matrix. -/
def yMat (ℓ : ℕ) : Matrix (Level ℓ) (Level ℓ) ℂ := (1 / (2 * Complex.I)) • (pMat ℓ - (pMat ℓ)ᴴ)

/-- The bond operator `∑_a S^a_x S^a_y`. -/
def bond (x y : Site d) : SpinOperator d ℓ :=
  siteOp x (xMat ℓ) * siteOp y (xMat ℓ) + siteOp x (yMat ℓ) * siteOp y (yMat ℓ) +
    siteOp x (zMat ℓ) * siteOp y (zMat ℓ)

theorem bond_symm (x y : Site d) : (bond x y : SpinOperator d ℓ) = bond y x := by
  by_cases h : x = y
  · rw [h]
  · unfold bond
    rw [(siteOp_commute h (xMat ℓ) (xMat ℓ)).eq, (siteOp_commute h (yMat ℓ) (yMat ℓ)).eq,
      (siteOp_commute h (zMat ℓ) (zMat ℓ)).eq]

theorem hamiltonian_eq_bond (Λ : Finset (Site d)) :
    (hamiltonian d ℓ Λ : SpinOperator d ℓ) = -∑ e ∈ volumeEdges Λ, bond e.1 e.2 := by
  rw [hamiltonian, NegMemClass.coe_neg, coe_sum_quasiLocal]
  simp only [MulMemClass.coe_mul, AddMemClass.coe_add, spinX_eq, spinY_eq, spinZ_eq]
  rfl

theorem B_ham_eq_bond (Λ : Finset (Site d)) :
    ReaderHB.ham d ℓ Λ = -∑ x ∈ Λ, ∑ i : Fin d,
      if x + Pi.single i 1 ∈ Λ then (bond x (x + Pi.single i 1) : SpinOperator d ℓ) else 0 := by
  simp only [ReaderHB.ham, ReaderHB.ebas, Fin.sum_univ_three, ReaderHB.spinComp, B_siteCLM_eq,
    B_Sx_eq, B_Sy_eq, B_Sz_eq]
  rfl

theorem B_ham_eq (Λ : Finset (Site d)) :
    ReaderHB.ham d ℓ Λ = (hamiltonian d ℓ Λ : SpinOperator d ℓ) := by
  rw [B_ham_eq_bond, hamiltonian_eq_bond, sum_volumeEdges_eq_B bond bond_symm]

theorem B_evolveFin_eq (Λ : Finset (Site d)) (t : ℝ) (A : QuasiLocal d ℓ) :
    ReaderHB.evolveFin d ℓ Λ t (A : SpinOperator d ℓ) =
      (finiteDynamics d ℓ Λ t A : SpinOperator d ℓ) := by
  rw [coe_finiteDynamics, ReaderHB.evolveFin, B_ham_eq]

theorem B_evolveFin_box (t : ℝ) (A : QuasiLocal d ℓ) :
    (fun k : ℕ => ReaderHB.evolveFin d ℓ (ReaderHB.box d k) t (A : SpinOperator d ℓ)) =
      fun k => ((finiteDynamics d ℓ (box d k) t A : QuasiLocal d ℓ) : SpinOperator d ℓ) := by
  funext k
  rw [box_eq_B]
  exact B_evolveFin_eq _ _ _

/-! ## The dynamics -/

theorem B_tendsto_of_conv (h : DynamicsConverges d ℓ) (t : ℝ) (A : QuasiLocal d ℓ) :
    Tendsto (fun k : ℕ => ReaderHB.evolveFin d ℓ (ReaderHB.box d k) t (A : SpinOperator d ℓ)) atTop
      (𝓝 ((dynamics d ℓ t A : QuasiLocal d ℓ) : SpinOperator d ℓ)) := by
  rw [B_evolveFin_box]
  exact (continuous_subtype_val.tendsto _).comp (h t A)

theorem B_tendsto_QL (h : DynamicsConverges d ℓ) (t : ℝ) (A : ReaderHB.QL d ℓ) :
    Tendsto (fun k : ℕ => ReaderHB.evolveFin d ℓ (ReaderHB.box d k) t (A : SpinOperator d ℓ)) atTop
      (𝓝 ((ofF (dynamics d ℓ t (toF A)) : ReaderHB.QL d ℓ) : SpinOperator d ℓ)) := by
  have hT := B_tendsto_of_conv h t (toF A)
  rw [coe_toF] at hT
  rw [coe_ofF]
  exact hT

/-- Under the frozen `DynamicsConverges d ℓ`, reader B's `tau` is the frozen `dynamics`. -/
theorem B_tau_eq (h : DynamicsConverges d ℓ) (t : ℝ) (A : ReaderHB.QL d ℓ) :
    toF (ReaderHB.tau d ℓ t A) = dynamics d ℓ t (toF A) := by
  have hex : ∃ C : ReaderHB.QL d ℓ,
      Tendsto (fun k : ℕ => ReaderHB.evolveFin d ℓ (ReaderHB.box d k) t
        (A : ReaderHB.HS d ℓ →L[ℂ] ReaderHB.HS d ℓ)) atTop
        (𝓝 (C : ReaderHB.HS d ℓ →L[ℂ] ReaderHB.HS d ℓ)) :=
    ⟨ofF (dynamics d ℓ t (toF A)), B_tendsto_QL h t A⟩
  unfold ReaderHB.tau
  rw [dite_cond_eq_true (eq_true hex)]
  apply Subtype.ext
  have hu := tendsto_nhds_unique hex.choose_spec (B_tendsto_QL h t A)
  rw [coe_toF, hu, coe_ofF]

theorem B_tau_ofF (h : DynamicsConverges d ℓ) (t : ℝ) (A : QuasiLocal d ℓ) :
    ReaderHB.tau d ℓ t (ofF A) = ofF (dynamics d ℓ t A) := by
  rw [← ofF_toF (ReaderHB.tau d ℓ t (ofF A)), B_tau_eq h, toF_ofF]

/-- Reader B's dynamics along boxes gives the frozen `DynamicsConverges`. -/
theorem dynConv_of_B (h : ∀ t A, B_dynBox_Stmt d ℓ t A) : DynamicsConverges d ℓ := by
  intro t A
  obtain ⟨C, hC⟩ := h t (ofF A)
  have hT : Tendsto (fun n : ℕ => finiteDynamics d ℓ (box d n) t A) atTop (𝓝 (toF C)) := by
    rw [tendsto_subtype_rng, coe_toF]
    have hfun := B_evolveFin_box (d := d) (ℓ := ℓ) t A
    rw [← hfun]
    have hC' : Tendsto (fun k : ℕ => ReaderHB.evolveFin d ℓ (ReaderHB.box d k) t
        ((ofF A : ReaderHB.QL d ℓ) : SpinOperator d ℓ)) atTop (𝓝 (C : SpinOperator d ℓ)) := hC
    rw [coe_ofF] at hC'
    exact hC'
  rw [dynamics, hT.limUnder_eq]
  exact hT

/-- The box sequence is monotone and exhausts `ℤ^d`. -/
theorem B_box_monotone : Monotone (ReaderHB.box d) := by
  intro k k' hk x hx
  simp only [ReaderHB.box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  constructor <;> omega

theorem B_box_exhaust (x : Site d) : ∃ k, x ∈ ReaderHB.box d k := by
  refine ⟨∑ i, (x i).natAbs, ?_⟩
  simp only [ReaderHB.box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  constructor <;> omega

theorem B_dynBox_of_dyn (t : ℝ) (A : ReaderHB.QL d ℓ) (h : B_dyn_Stmt d ℓ t A) :
    B_dynBox_Stmt d ℓ t A := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC (ReaderHB.box d) B_box_monotone B_box_exhaust⟩

/-! ## Translations -/

theorem B_shift_conj (x : Site d) (T : SpinOperator d ℓ) :
    ReaderHB.shiftOp d ℓ x * T * ReaderHB.shiftOp d ℓ (-x) =
      operatorRelabel d ℓ (Equiv.addLeft x) T := by
  ext v c
  simp only [op_mul_apply, operatorRelabel, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    l2Reindex_apply', ReaderHB.shiftOp, B_pc_apply, ite_true]
  have h1 : ReaderHB.shiftCfg d ℓ (-x) c = (Finsupp.equivCongrLeft (Equiv.addLeft x)).symm c := by
    ext y
    simp [ReaderHB.shiftCfg, Finsupp.equivMapDomain_apply, add_comm]
  have h2 : (ReaderHB.pc (fun _ => True) (ReaderHB.shiftCfg d ℓ (-(-x)))
      (fun _ _ _ _ h => ReaderHB.shiftCfg_injective d ℓ (-(-x)) h) v : SpinHilbert d ℓ) =
      (l2Reindex (Finsupp.equivCongrLeft (Equiv.addLeft x))).symm v := by
    ext τ
    rw [B_pc_apply, l2Reindex_symm_apply', ite_true]
    have h3 : ReaderHB.shiftCfg d ℓ (-(-x)) τ = Finsupp.equivCongrLeft (Equiv.addLeft x) τ := by
      ext y
      simp [ReaderHB.shiftCfg, Finsupp.equivMapDomain_apply, Finsupp.equivCongrLeft_apply,
        add_comm]
    rw [h3]
  rw [h1, h2]

theorem B_conj_mem (x : Site d) (A : ReaderHB.QL d ℓ) :
    ((ofF (translation d ℓ x (toF A)) : ReaderHB.QL d ℓ) : SpinOperator d ℓ) =
      ReaderHB.shiftOp d ℓ x * (A : SpinOperator d ℓ) * ReaderHB.shiftOp d ℓ (-x) := by
  rw [coe_ofF, translation_coe, coe_toF, B_shift_conj]

/-- Reader B's `reading_translation`, proved outright. -/
theorem B_translation_proved : ∀ (d ℓ : ℕ) (x : Site d) (A : ReaderHB.QL d ℓ), B_transl_Stmt d ℓ x A :=
  fun _ _ x A => ⟨ofF (translation _ _ x (toF A)), B_conj_mem x A⟩

theorem B_transl_eq (x : Site d) (A : ReaderHB.QL d ℓ) :
    toF (ReaderHB.transl d ℓ x A) = translation d ℓ x (toF A) := by
  have hex : ∃ C : ReaderHB.QL d ℓ, (C : ReaderHB.HS d ℓ →L[ℂ] ReaderHB.HS d ℓ) =
      ReaderHB.shiftOp d ℓ x * (A : ReaderHB.HS d ℓ →L[ℂ] ReaderHB.HS d ℓ) *
        ReaderHB.shiftOp d ℓ (-x) :=
    B_translation_proved d ℓ x A
  unfold ReaderHB.transl
  rw [dite_cond_eq_true (eq_true hex)]
  apply Subtype.ext
  rw [coe_toF, hex.choose_spec, ← B_conj_mem, coe_ofF]

/-! ## States -/

/-- Reader B's functional from a frozen one. -/
def pullB (ω : QuasiLocal d ℓ →ₗ[ℂ] ℂ) : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ where
  toFun A := ω (toF A)
  map_add' A B := by rw [toF_add, map_add]
  map_smul' c A := by rw [toF_smul, map_smul, RingHom.id_apply]

/-- A frozen functional from reader B's one. -/
def pushB (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) : QuasiLocal d ℓ →ₗ[ℂ] ℂ where
  toFun A := ω (ofF A)
  map_add' A B := by rw [ofF_add, map_add]
  map_smul' c A := by rw [ofF_smul, map_smul, RingHom.id_apply]

/-! ## The two directions -/

theorem pullB_apply (ω : QuasiLocal d ℓ →ₗ[ℂ] ℂ) (A : ReaderHB.QL d ℓ) : pullB ω A = ω (toF A) := rfl

theorem pushB_apply (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (A : QuasiLocal d ℓ) : pushB ω A = ω (ofF A) := rfl

/-- Reader B's functional attached to a frozen state. -/
def stateB (ω : State d ℓ) : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ := pullB (ω.functional : QuasiLocal d ℓ →ₗ[ℂ] ℂ)

theorem stateB_apply (ω : State d ℓ) (A : ReaderHB.QL d ℓ) : stateB ω A = ω.functional (toF A) := by
  rw [stateB, pullB_apply, ContinuousLinearMap.coe_coe]

theorem stateB_isState (ω : State d ℓ) : ReaderHB.IsState d ℓ (stateB ω) := by
  refine ⟨fun A => ?_, ?_⟩
  · rw [stateB_apply, toF_mul, toF_star]
    exact (pos_iff _).mp (ω.positive (toF A))
  · rw [stateB_apply, toF_one]
    exact ω.normalized

theorem stateB_isKMS (hdyn : DynamicsConverges d ℓ) (β : ℝ) (ω : State d ℓ) (h : IsKMS β ω) :
    ReaderHB.IsKMS d ℓ β (stateB ω) := by
  intro A B
  obtain ⟨F, hc, hd', hb, h1, h2⟩ := h.2 (toF A) (toF B)
  refine ⟨F, hb, hc, hd', fun t => ⟨?_, ?_⟩⟩
  · rw [h1, stateB_apply, toF_mul, B_tau_eq hdyn]
  · rw [h2, stateB_apply, toF_mul, B_tau_eq hdyn]

theorem stateB_transInv (ω : State d ℓ) (h : TranslationInvariant ω) :
    ReaderHB.IsTransInv d ℓ (stateB ω) := by
  intro x A
  rw [stateB_apply, stateB_apply, B_transl_eq]
  exact h x (toF A)

theorem Sval_div_four : ReaderHB.Sval ℓ / 4 = (ℓ : ℝ) / 8 := by
  unfold ReaderHB.Sval
  ring

theorem B_of_frozen : FrozenMain → B_main_Stmt := by
  intro hF d hd ℓ hℓ
  obtain ⟨hdyn, β₀, hβ₀, hβ⟩ := hF d ℓ hd hℓ
  refine ⟨β₀, hβ₀, fun β hβ' => ?_⟩
  obtain ⟨ω, hTI, hKMS, -, hre⟩ := hβ β hβ'
  refine ⟨stateB ω, stateB_isState ω, stateB_isKMS hdyn β ω hKMS, stateB_transInv ω hTI, ?_⟩
  rw [stateB_apply, B_Sz0_eq, Sval_div_four]
  exact hre

theorem pushB_pos (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (h : ReaderHB.IsState d ℓ ω) (a : QuasiLocal d ℓ) :
    0 ≤ pushB ω (star a * a) := by
  rw [pushB_apply, ofF_mul, ofF_star]
  exact h.1 (ofF a)

/-- The frozen state attached to reader B's state (continuity is automatic). -/
def stateF (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (h : ReaderHB.IsState d ℓ ω) : State d ℓ where
  functional := ⟨pushB ω, continuous_of_pos (pushB ω) (pushB_pos ω h)⟩
  normalized := by
    change pushB ω 1 = 1
    rw [pushB_apply, ofF_one]
    exact h.2
  positive A := (pos_iff _).mpr (pushB_pos ω h A)

theorem stateF_apply (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (h : ReaderHB.IsState d ℓ ω) (A : QuasiLocal d ℓ) :
    (stateF ω h).functional A = ω (ofF A) := rfl

theorem stateF_transInv (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (h : ReaderHB.IsState d ℓ ω)
    (hT : ReaderHB.IsTransInv d ℓ ω) : TranslationInvariant (stateF ω h) := by
  intro x A
  rw [stateF_apply, stateF_apply, ← hT x (ofF A)]
  congr 1
  rw [← ofF_toF (ReaderHB.transl d ℓ x (ofF A)), B_transl_eq, toF_ofF]

theorem stateF_isKMS (hdyn : DynamicsConverges d ℓ) (β : ℝ) (hβ : 0 < β)
    (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (h : ReaderHB.IsState d ℓ ω) (hK : ReaderHB.IsKMS d ℓ β ω) :
    IsKMS β (stateF ω h) := by
  refine ⟨hβ, fun A B => ?_⟩
  obtain ⟨F, hb, hc, hd', hF⟩ := hK (ofF A) (ofF B)
  refine ⟨F, hc, hd', hb, fun t => ?_, fun t => ?_⟩
  · rw [(hF t).1, B_tau_ofF hdyn, stateF_apply, ofF_mul]
  · rw [(hF t).2, B_tau_ofF hdyn, stateF_apply, ofF_mul]

theorem stateF_im (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (h : ReaderHB.IsState d ℓ ω) :
    ((stateF ω h).functional (spinZ d ℓ 0)).im = 0 :=
  im_of_selfAdjoint (pushB ω) (pushB_pos ω h) _ (spinZ_isSelfAdjoint 0)

theorem stateF_Sz (ω : ReaderHB.QL d ℓ →ₗ[ℂ] ℂ) (h : ReaderHB.IsState d ℓ ω) :
    (stateF ω h).functional (spinZ d ℓ 0) = ω (ReaderHB.Sz0 d ℓ) := by
  rw [stateF_apply, ← B_Sz0_eq, ofF_toF]

/-- The converse, with reader B's dynamics statement only along the box sequence and only in the range
`3 ≤ d`, `1 ≤ ℓ` of the theorem: this is all that is used. -/
theorem frozen_of_B_boxes (hB : B_main_Stmt)
    (hdyn : ∀ d ℓ : ℕ, 3 ≤ d → 1 ≤ ℓ → ∀ t A, B_dynBox_Stmt d ℓ t A) : FrozenMain := by
  intro d ℓ hd hℓ
  have hdc : DynamicsConverges d ℓ := dynConv_of_B (hdyn d ℓ hd hℓ)
  refine ⟨hdc, ?_⟩
  obtain ⟨β₀, hβ₀, hβ⟩ := hB d hd ℓ hℓ
  refine ⟨β₀, hβ₀, fun β hβ' => ?_⟩
  obtain ⟨ω, hS, hKMS, hTI, hSz⟩ := hβ β hβ'
  refine ⟨stateF ω hS, stateF_transInv ω hS hTI,
    stateF_isKMS hdc β (lt_of_lt_of_le hβ₀ hβ') ω hS hKMS, stateF_im ω hS, ?_⟩
  rw [stateF_Sz, ← Sval_div_four]
  exact hSz

/-- The requested form: reader B's main statement and reader B's full `reading_dynamics` statement give the
frozen statement (only the box instance of the dynamics hypothesis, for `3 ≤ d`, `1 ≤ ℓ`, is used:
see `frozen_of_B_boxes`). -/
theorem frozen_of_B : B_main_Stmt → (∀ d ℓ t A, B_dyn_Stmt d ℓ t A) → FrozenMain :=
  fun hB hdyn => frozen_of_B_boxes hB fun d ℓ _ _ t A => B_dynBox_of_dyn t A (hdyn d ℓ t A)

/-- The frozen statement gives reader B's dynamics statement along the box sequence. -/
theorem B_dyn_boxes_of_frozen : FrozenMain → ∀ d ℓ : ℕ, 3 ≤ d → 1 ≤ ℓ → ∀ (t : ℝ)
    (A : ReaderHB.QL d ℓ), B_dynBox_Stmt d ℓ t A := by
  intro hF d ℓ hd hℓ t A
  exact ⟨ofF (dynamics d ℓ t (toF A)), B_tendsto_QL (hF d ℓ hd hℓ).1 t A⟩

end


/-! Coverage links (orchestrator, run 2026-12-09T0828Z): the copied statements are the reading theorems' types
(`Iff.rfl`, definitional; the `run_cmd` check above compares them at reducible transparency). -/
example : B_main_Stmt ↔ type_of% @ReaderHB.reading_main := Iff.rfl
example : (∀ d twoS t A, B_dyn_Stmt d twoS t A) ↔ type_of% @ReaderHB.reading_dynamics := Iff.rfl
example : (∀ d twoS x A, B_transl_Stmt d twoS x A) ↔ type_of% @ReaderHB.reading_translation := Iff.rfl

end ClosureH

#print axioms ClosureH.B_elemOp_eq
#print axioms ClosureH.B_siteCLM_eq
#print axioms ClosureH.B_QL_eq
#print axioms ClosureH.B_ham_eq
#print axioms ClosureH.B_evolveFin_eq
#print axioms ClosureH.B_Sz0_eq
#print axioms ClosureH.B_tau_eq
#print axioms ClosureH.B_transl_eq
#print axioms ClosureH.B_translation_proved
#print axioms ClosureH.dynConv_of_B
#print axioms ClosureH.B_of_frozen
#print axioms ClosureH.frozen_of_B_boxes
#print axioms ClosureH.frozen_of_B
#print axioms ClosureH.B_dyn_boxes_of_frozen
