import Closure.StackMachineG
import Closure.TM2ComposeP

/-!
# A reader's alphabet in front of a machine (run 2026-12-10T2028Z, general tool; A3 readers A and B)

`pre α F c₀ M cM = idTM α ; F ; M`: the identity machine over the reader's input alphabet `α`, a front
machine `F` (e.g. a `StackMachineG` translator over `α ⊕ Bool`, fed through the letter map
`c₀ : α → F.Γ F.k₀`), then a machine `M` (fed through `cM`). Its input stack alphabet is exactly `α`
(`inEquiv`), so it can witness a reading whose machine must read `α`. `pre_outputs` composes the runs.
-/

open Turing

namespace ETHABCompose

variable (α : Type) [Fintype α] (F : FinTM2) (c₀ : α → F.Γ F.k₀) (M : FinTM2)
  (cM : F.Γ F.k₁ → M.Γ M.k₀)

/-- `idTM α ; F ; M`. -/
noncomputable def pre : FinTM2 :=
  TM2Compose.comp (TM2Compose.comp (StackMachineG.idTM α) F c₀) M cM

/-- The input stack of `pre` has alphabet `α`. -/
def inEquiv : (pre α F c₀ M cM).Γ (pre α F c₀ M cM).k₀ ≃ α := Equiv.refl α

/-- The output stack of `pre` is `M`'s. -/
theorem outEq : (pre α F c₀ M cM).Γ (pre α F c₀ M cM).k₁ = M.Γ M.k₁ := rfl

/-- **Runs compose**: `F` turns `w` (letters mapped by `c₀`) into `y`, `M` turns `y` (mapped by `cM`)
into `z`. -/
noncomputable def pre_outputs (w : List α) (y : List (F.Γ F.k₁)) (z : List (M.Γ M.k₁)) (tF tM : ℕ)
    (hF : TM2OutputsInTime F (w.map c₀) (some y) tF)
    (hM : TM2OutputsInTime M (y.map cM) (some z) tM) :
    TM2OutputsInTime (pre α F c₀ M cM) w (some z)
      (1 + 2 * (w.length + 1) + tF + 2 * (y.length + 1) + tM) :=
  TM2Compose.outputsInTime (M₁ := TM2Compose.comp (StackMachineG.idTM α) F c₀) (M₂ := M) cM w y z
    (1 + 2 * (w.length + 1) + tF) tM
    (TM2Compose.outputsInTime (M₁ := StackMachineG.idTM α) (M₂ := F) c₀ w w y 1 tF
      (StackMachineG.idTM_outputs α w) hF) hM

theorem pre_fin (hF : ∀ k, Finite (F.Γ k)) (hM : ∀ k, Finite (M.Γ k)) :
    ∀ k, Finite ((pre α F c₀ M cM).Γ k) := by
  intro k
  rcases k with (k | k | u) | k | u
  · exact (inferInstanceAs (Finite α))
  · exact hF k
  · exact hF F.k₀
  · exact hM k
  · exact hM M.k₀

end ETHABCompose

#print axioms ETHABCompose.pre_outputs
#print axioms ETHABCompose.pre_fin
