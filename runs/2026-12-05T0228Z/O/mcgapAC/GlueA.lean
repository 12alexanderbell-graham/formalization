import Closure.MCANorm
import Closure.MCBGlue
import Closure.UGAIn

/-!
# O155 reader A's `reading_maxcut_gap` from OpenAI's library, modulo the edge-list generator (run 2026-12-05T0228Z, fork E)

Reader A's map is `φ ↦ normA (construct (encFormula (toFrozenA φ)))`: reader A's input bridge `UGA.inA` (reader A's
3SAT words to OpenAI's formula words), OpenAI's own machine (`MCGap.gap_core`, re-typed by `MCB.retype`), the
edge-list generator `g` (`Raw.outE false`, built separately as `MCB.genEComp false`), reader A's counting machine
`UGA.ubAComp`. `MCB.langA`: OpenAI's formula word of `toFrozenA φ` is in the library's 3SAT language exactly when
`φ` is satisfiable. Values: `normA_Val` (`maxCut / M`), with the arithmetic of reader B's closure (`ξ = ε/3`).
-/

open Turing OAI OAI.OptimalMaxCut

set_option linter.unusedVariables false

namespace MCB

/-! ## Item 4: reader A's formulas in the library's 3SAT language -/

section Input
open OAI.MaxCutGames.BinaryFormula OAI.MaxCutGames.BinaryEncoding

theorem frameUG_eq_MC : ∀ l : List Bool, ClosureUGT.frame l = frame l
  | [] => rfl
  | b :: l => by simp [ClosureUGT.frame, frame, frameUG_eq_MC l]

/-- Reader A's formula as a library formula (polarity `positive = !neg`). -/
def toMCA (φ : ReaderA.Formula3) : Formula :=
  ⟨φ.map fun c => #v[⟨c.1.var, !c.1.neg⟩, ⟨c.2.1.var, !c.2.1.neg⟩, ⟨c.2.2.var, !c.2.2.neg⟩]⟩

theorem encFormula_eq_MC (φ : ReaderA.Formula3) :
    ClosureUGT.encFormula (ClosureUGT.toFrozenA φ) = formulaBits (toMCA φ) := by
  unfold ClosureUGT.encFormula ClosureUGT.toFrozenA formulaBits toMCA
  simp only
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [List.map_cons, ClosureUGT.encClauses, clausesBits] at ih ⊢
    rw [ih]
    simp [ClosureUGT.encClause, ClosureUGT.encLit, clauseBits, literalBits, nameBits, frameUG_eq_MC]

theorem litMCA_eval (a : ℕ → Bool) (l : ReaderA.Lit) :
    (⟨l.var, !l.neg⟩ : Literal).eval a = l.eval a := by
  rcases l with ⟨v, n⟩
  cases n <;> simp [Literal.eval, ReaderA.Lit.eval]

theorem toMCA_sat (φ : ReaderA.Formula3) : (toMCA φ).Satisfiable ↔ ReaderA.Satisfiable3 φ := by
  simp only [Formula.Satisfiable, toMCA, List.mem_map, ReaderA.Satisfiable3,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine exists_congr fun a => forall₂_congr fun c _ => ?_
  simp [Clause.eval, ReaderA.clause3Sat, ← litMCA_eval, Bool.or_eq_true, or_assoc]

/-- **Item 4.** -/
theorem langA (φ : ReaderA.Formula3) :
    MaxCutGames.BinaryLanguage.language (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)) ↔
      ReaderA.Satisfiable3 φ := by
  rw [encFormula_eq_MC, ← toMCA_sat]
  unfold MaxCutGames.BinaryLanguage.language
  rw [decodeFormula_encoded]
  simp

end Input

/-! ## Item 5: the glue, parametrised by the generator -/

/-- Re-type the output encoding of a machine whose output encoding is the identity. -/
noncomputable def retypeOut {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {F : α → List Bool}
    {f : α → β} (c : TM2ComputableInPolyTime ea (id : List Bool → List Bool) F) (h : ∀ a, F a = eb (f a)) :
    TM2ComputableInPolyTime ea eb f where
  tm := c.tm
  inputAlphabet := c.inputAlphabet
  outputAlphabet := c.outputAlphabet
  time := c.time
  outputsFun a := by simpa only [id, h] using c.outputsFun a

/-- **Reader A's thm:gap of the Max-Cut paper, from theorems proved in OpenAI's library and any typed
polynomial-time machine for the edge-list stream.** -/
theorem closure_A_of_gen
    (g : TM2ComputableInPolyTime Raw.enc (id : List Bool → List Bool) (Raw.outE false))
    (hg : ∀ k, Finite (g.tm.Γ k)) : type_of% @ReaderA.reading_maxcut_gap := by
  intro t ht0 ht1 ε hε _
  obtain ⟨construct, pc, hfin, hsmall, hedge, hyes, hno⟩ :=
    MCGap.gap_core t ht0 ht1 (ε / 3) (by positivity)
  let c1 := TM2Compose.Poly'.compPoly UGA.inA.comp (retype pc hsmall)
  let c2 := TM2Compose.Poly'.compPoly c1 g
  let c3 := TM2Compose.Poly'.compPoly c2 UGA.ubAComp
  have f1 : ∀ k, Finite (c1.tm.Γ k) := compPoly_finite' _ _ UGA.inA.fin hfin
  have f2 : ∀ k, Finite (c2.tm.Γ k) := compPoly_finite' _ _ f1 hg
  have f3 : ∀ k, Finite (c3.tm.Γ k) := compPoly_finite' _ _ f2 UGA.ubAComp_fin
  let fA : ReaderA.Formula3 → ReaderA.WGraph :=
    fun φ => normA (construct (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)))
  have hval : ∀ φ, (UGA.ubA 0 ∘ Raw.outE false ∘ (fun w => rawOf (construct w) (hsmall w)) ∘
      (fun φ => ClosureUGT.encFormula (ClosureUGT.toFrozenA φ))) φ = ReaderA.encWGraph (fA φ) := by
    intro φ
    exact ubA_streamE _
  refine ⟨fA, ⟨retypeOut c3 hval, f3⟩, fun φ => ⟨?_, ?_⟩⟩
  · intro hs
    set S := construct (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)) with hS
    have hy := hyes _ ((langA φ).2 hs)
    have he := hedge (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ))
    rw [← hS] at hy he
    show (1 + (t : ℝ)) / 2 - ε ≤ ((normA S).Val : ℝ)
    rw [normA_Val, Mv_eq]
    have hsc : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
    have hMle : ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) ≤ S.scale * (1 + ε / 3) := by
      rw [Nat.cast_max]
      exact max_le (by nlinarith) he
    have hM : (0 : ℝ) < ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) :=
      lt_of_lt_of_le hsc (by exact_mod_cast le_max_left _ _)
    have := yes_arith (S.graph.maxCut : ℝ) S.scale _ t (ε / 3) hsc hM (by positivity) (by positivity)
      (by exact_mod_cast ht1) hMle hy
    simp only [Rat.cast_div, Rat.cast_natCast]
    linarith
  · intro hs
    set S := construct (ClosureUGT.encFormula (ClosureUGT.toFrozenA φ)) with hS
    have hn := hno _ (fun h => hs ((langA φ).1 h))
    rw [← hS] at hn
    show ((normA S).Val : ℝ) ≤ (1 + ReaderA.Bfun t) / 2 + ε
    rw [normA_Val, Mv_eq]
    have hsc : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
    have hM : (S.scale : ℝ) ≤ ((max S.scale (MCGap.edgeCount S.graph) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have := no_arith (S.graph.maxCut : ℝ) S.scale _ _ hsc (by positivity) hM hn
    simp only [Rat.cast_div, Rat.cast_natCast]
    unfold ReaderA.Bfun
    linarith

end MCB

#print axioms MCB.langA
#print axioms MCB.closure_A_of_gen
