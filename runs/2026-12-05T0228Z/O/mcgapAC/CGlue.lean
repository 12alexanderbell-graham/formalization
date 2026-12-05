import Closure.MCCIn
import Closure.MCBGlue
import Closure.UGCIn

/-!
# O155 reader C's `reading_maxcut_gap` from OpenAI's library, given the edge-list generator (run 2026-12-05T0228Z, fork F)

Reduction on reader C's formula `φ` (typed: reader C's `encCNF3`):
1. `UGC.inC` (reader C's words to OpenAI's formula word `ClosureUGT.encFormula (toFrozenC φ)`, `5|w| + 5` steps);
2. OpenAI's machine (`MCGap.gap_core`), re-typed to the generator's input by `MCB.retype`;
3. the edge-list generator `g` (`Raw.outE true`; fork D's `MCB.genEComp true`);
4. reader C's counting machine `UGC.ubCComp` (unary counts to `encNum`).
The graph is `MCB.normC (construct …)`: a probability distribution on its edges (`normC_dist`), maximum cut
`maxCut / M` (`normC_maxCut`); arithmetic as reader B's (`MCB.yes_arith`, `MCB.no_arith`, `ξ = ε/3`).
-/

open Turing OAI OAI.OptimalMaxCut

namespace MCB

/-- Re-type a machine's output encoding: `id` of `F a` is `eb (f a)`. -/
noncomputable def retypeOut {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {F : α → List Bool} {f : α → β}
    (h : TM2ComputableInPolyTime ea (id : List Bool → List Bool) F) (hF : ∀ a, F a = eb (f a)) :
    TM2ComputableInPolyTime ea eb f where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by simpa only [id, hF] using h.outputsFun a

/-- **Reader C's thm:gap, given the edge-list generator.** -/
theorem closure_C_of_gen (g : TM2ComputableInPolyTime Raw.enc (id : List Bool → List Bool) (Raw.outE true))
    (hg : ∀ k, Finite (g.tm.Γ k)) : type_of% @ReaderC.reading_maxcut_gap := by
  intro t ht0 ht1 ε hε _
  obtain ⟨construct, pc, hfin, hsmall, hedge, hyes, hno⟩ :=
    MCGap.gap_core t ht0 ht1 (ε / 3) (by positivity)
  let c1 := TM2Compose.Poly'.compPoly UGC.inC.comp (retype pc hsmall)
  let c2 := TM2Compose.Poly'.compPoly c1 g
  let c3 := TM2Compose.Poly'.compPoly c2 UGC.ubCComp
  have f1 : ∀ k, Finite (c1.tm.Γ k) := compPoly_finite' _ _ UGC.inC.fin hfin
  have f2 : ∀ k, Finite (c2.tm.Γ k) := compPoly_finite' _ _ f1 hg
  have f3 : ∀ k, Finite (c3.tm.Γ k) := compPoly_finite' _ _ f2 UGC.ubCComp_fin
  let fC : ReaderC.CNF3 → ReaderC.WGraph := fun φ => normC (construct (ClosureUGT.encFormula (UGC.toFrozenC φ)))
  have hF : ∀ φ, (UGC.ubC 0 ∘ Raw.outE true ∘ (fun w => rawOf (construct w) (hsmall w)) ∘
      (fun φ => ClosureUGT.encFormula (UGC.toFrozenC φ))) φ = ReaderC.encWGraph (fC φ) := fun φ =>
    ubC_streamE _
  refine ⟨fC, ⟨retypeOut c3 hF, f3⟩, fun φ => ⟨normC_dist _, ?_, ?_⟩⟩
  · intro hs
    set S := construct (ClosureUGT.encFormula (UGC.toFrozenC φ)) with hS
    have hy := hyes _ ((langC φ).2 hs)
    have he := hedge (ClosureUGT.encFormula (UGC.toFrozenC φ))
    rw [← hS] at hy he
    show _ ≤ (normC S).maxCut
    rw [normC_maxCut, Mv_eq]
    have hsc : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
    have hMle : ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) ≤ S.scale * (1 + ε / 3) := by
      rw [Nat.cast_max]
      exact max_le (by nlinarith) he
    have hM : (0 : ℝ) < ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) :=
      lt_of_lt_of_le hsc (by exact_mod_cast le_max_left _ _)
    have := yes_arith (S.graph.maxCut : ℝ) S.scale _ t (ε / 3) hsc hM (by positivity) (by positivity)
      (by exact_mod_cast ht1) hMle hy
    linarith
  · intro hs
    set S := construct (ClosureUGT.encFormula (UGC.toFrozenC φ)) with hS
    have hn := hno _ (fun h => hs ((langC φ).1 h))
    rw [← hS] at hn
    show (normC S).maxCut ≤ _
    rw [normC_maxCut, Mv_eq]
    have hsc : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
    have hM : (S.scale : ℝ) ≤ ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have := no_arith (S.graph.maxCut : ℝ) S.scale _ _ hsc (by positivity) hM hn
    unfold ReaderC.Bfun
    linarith

end MCB

#print axioms MCB.closure_C_of_gen
