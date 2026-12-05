import Closure.DFConvBoundHalts
import Closure.DFVSBIface

/-!
# O155 reader B, DFVS: the output converters `DFConv.convGK : DFVSB.ConvGK` and `DFConv.convG : DFVSB.ConvG`
(run 2026-12-04T2228Z)

The machine `DFConv.spec wk` (run 2026-12-04T2028Z's `DMachine.lean`) as a function: its output on every word
(`outF`, halting within `EI |w|` steps with every other stack empty: `DBoundHalts.lean`, `E_init`), which on every
frozen word `GapInstance.bits I` is reader B's `encDigraph (toD I.graph)` (followed by `encNat I.k` when `wk`):
`run_valid` (`DValid.lean`).
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFConv

theorem runs_done_none' (wk : Bool) (S : Fin 14 → List Bool) : ∀ t, 0 < t →
    (flip bind (step (spec wk)))^[t] (some (.done S)) = none
  | t + 1, _ => by
    rw [Function.iterate_succ_apply]
    exact StackMachine.iter_none _ t

theorem doneUnique (wk : Bool) {c : Cfg (Fin 14) DQ} {S₁ S₂ : Fin 14 → List Bool} {t₁ t₂ : ℕ}
    (h₁ : Runs (spec wk) c (.done S₁) t₁) (h₂ : Runs (spec wk) c (.done S₂) t₂) : S₁ = S₂ := by
  unfold Runs at h₁ h₂
  rcases Nat.lt_trichotomy t₁ t₂ with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show t₁ + d + 1 = (d + 1) + t₁ by omega, Function.iterate_add_apply, h₁,
      runs_done_none' wk S₁ (d + 1) (by omega)] at h₂
    cases h₂
  · rw [h₁] at h₂; cases h₂; rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show t₂ + d + 1 = (d + 1) + t₂ by omega, Function.iterate_add_apply, h₂,
      runs_done_none' wk S₂ (d + 1) (by omega)] at h₁
    cases h₁

/-- **The function computed by the machine** (its output, which exists on every word). -/
noncomputable def outF (wk : Bool) (w : List Bool) : List Bool := (Classical.choose (E_init wk w)) 13

theorem outF_spec (wk : Bool) (w : List Bool) : ∃ t ≤ EI w.length,
    Runs (spec wk) (init w) (.done (Function.update (fun _ => []) 13 (outF wk w))) t := by
  obtain ⟨⟨t, ht, hr⟩, h0⟩ := Classical.choose_spec (E_init wk w)
  refine ⟨t, ht, ?_⟩
  have e : Classical.choose (E_init wk w) = Function.update (fun _ => []) 13 (outF wk w) := by
    funext k; by_cases hk : k = 13
    · subst hk; simp [outF]
    · rw [Function.update_of_ne hk, h0 k hk]
  rw [← e]; exact hr

theorem outF_eq (wk : Bool) (w y : List Bool) (h : Reach wk (init w) (.done (Function.update (fun _ => []) 13 y))) :
    outF wk w = y := by
  obtain ⟨t, h⟩ := h
  obtain ⟨t', -, h'⟩ := outF_spec wk w
  have := congrFun (doneUnique wk h' h) 13
  simpa using this

theorem EI_le (L : ℕ) : EI L ≤ 1000 * (L + 3) ^ 4 := by
  simp only [EI, EN, EH, ES, EM, ET, EF, EB, MM, rowC]
  nlinarith [Nat.zero_le L, Nat.zero_le (L * L), Nat.zero_le (L * L * L), Nat.zero_le (L * L * L * L)]

noncomputable def computable (wk : Bool) : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (outF wk) :=
  StackMachine.computable (spec wk) .kR 0 13 (outF wk) (Polynomial.C 1000 * (Polynomial.X + 3) ^ 4) fun w => by
    obtain ⟨t, ht, hr⟩ := outF_spec wk w
    exact ⟨t, by simpa using le_trans ht (EI_le w.length), hr⟩

theorem computable_finite (wk : Bool) : ∀ k, Finite ((computable wk).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

theorem out_true (I : OAI.DirectedFeedback.GapInstance) :
    out true I = ReaderB.encDigraph (DFVSB.toD I.graph) ++ ReaderB.encNat I.k := by
  simp [out, tableF, ReaderB.encDigraph, DFVSB.toD, encN, ReaderB.encNat]

theorem out_false (I : OAI.DirectedFeedback.GapInstance) :
    out false I = ReaderB.encDigraph (DFVSB.toD I.graph) := by
  simp [out, tableF, ReaderB.encDigraph, DFVSB.toD, encN, ReaderB.encNat]

/-- **The converter for `reading_dfvs_main`**: OpenAI's gap-instance word to reader B's `(digraph, k)` word. -/
noncomputable def convGK : DFVSB.ConvGK where
  F := outF true
  spec I := (outF_eq true _ _ (run_valid true I)).trans (out_true I)
  comp := computable true
  fin := computable_finite true

/-- **The converter for `reading_dfvs_approx`**: OpenAI's gap-instance word to reader B's digraph word. -/
noncomputable def convG : DFVSB.ConvG where
  F := outF false
  spec I := (outF_eq false _ _ (run_valid false I)).trans (out_false I)
  comp := computable false
  fin := computable_finite false

end DFConv

#print axioms DFConv.convGK
#print axioms DFConv.convG
