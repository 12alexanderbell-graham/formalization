import Closure.VCBConvHaltC
import Closure.VCBConvInv
import Closure.VCBConvRunE

/-!
# O155 reader B: the edge-list-to-adjacency converter `VCBConv.conv : VCB.ConvVC`

The machine of `CVMachine.lean` (run 2026-12-04T1828Z) as a value of `VCB.ConvVC`: its function is its output
(`outF`, halting on every word within `50 (|w| + 1)³` steps with every other stack empty: `CVHalt*.lean`), and on
every frozen word `ExplicitGraph.bits G` that output is reader B's `encGraph (toG G)` (`run_valid`, `CVRunA`–`E`).
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCBConv

theorem dec (q : VQ) (S : Fin 15 → List Bool) (q' : VQ) (S' : Fin 15 → List Bool)
    (hI : Inv (.run q S)) (h : step spec (.run q S) = some (.run q' S')) : Φ q' S' < Φ q S :=
  lt_of_le_of_lt (Ψ_mono q' S' (TT_le q S q' S' h)) (decΨ q S q' S' (TT S) hI le_rfl h)

/-! ## The function computed, and polynomial time on every word -/

theorem Φ_init_le (w : List Bool) : Φ .hM (Function.update (fun _ => []) 0 w) + 1 ≤ 50 * (w.length + 1) ^ 3 := by
  simp [Φ, Ψ, H, IW, TT, Sg, ln, Function.update_apply]
  nlinarith [Nat.zero_le (w.length ^ 3), Nat.zero_le (w.length ^ 2), Nat.zero_le w.length]

theorem halts (w : List Bool) : ∃ S' : Fin 15 → List Bool, ∃ t ≤ 50 * (w.length + 1) ^ 3,
    Runs spec (init w) (.done S') t ∧ ∀ k, k ≠ 14 → S' k = [] := by
  obtain ⟨t, ht, S', hr⟩ := halts_of_potential_inv spec Inv inv_step Φ dec .hM
    (Function.update (fun _ => []) 0 w) (by simp [Inv, InvQ, Z, ln, Function.update_apply])
  refine ⟨S', t, ?_, hr, ?_⟩
  · exact le_trans ht (Φ_init_le w)
  · exact runs_inv spec InvD invD_step t (init w) (.done S') (by simp [init, InvD, InvDQ]) hr

/-- **The function computed by the machine** (its output, which exists on every word). -/
noncomputable def outF (w : List Bool) : List Bool := (Classical.choose (halts w)) 14

theorem outF_spec (w : List Bool) : ∃ t ≤ 50 * (w.length + 1) ^ 3,
    Runs spec (init w) (.done (Function.update (fun _ => []) 14 (outF w))) t := by
  obtain ⟨t, ht, hr, h0⟩ := Classical.choose_spec (halts w)
  refine ⟨t, ht, ?_⟩
  have e : Classical.choose (halts w) = Function.update (fun _ => []) 14 (outF w) := by
    funext k; by_cases hk : k = 14
    · subst hk; simp [outF]
    · rw [Function.update_of_ne hk, h0 k hk]
  rw [← e]; exact hr

theorem outF_eq (w y : List Bool) (h : Reach (init w) (.done (Function.update (fun _ => []) 14 y))) :
    outF w = y := by
  obtain ⟨t, h⟩ := h
  obtain ⟨t', -, h'⟩ := outF_spec w
  have := congrFun (done_unique spec h' h) 14
  simpa using this

noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) outF :=
  StackMachine.computable spec .hM 0 14 outF (Polynomial.C 50 * (Polynomial.X + 1) ^ 3) fun w => by
    obtain ⟨t, ht, hr⟩ := outF_spec w
    exact ⟨t, by simpa using ht, hr⟩

theorem computable_finite : ∀ k, Finite (computable.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

/-- **The converter**: OpenAI's edge-list word of a graph to reader B's adjacency word of the same graph. -/
noncomputable def conv : VCB.ConvVC where
  F := outF
  spec G := outF_eq _ _ (run_valid G)
  comp := computable
  fin := computable_finite

end VCBConv

#print axioms VCBConv.conv
