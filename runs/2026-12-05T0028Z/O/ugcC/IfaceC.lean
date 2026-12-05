import Closure.UGBDef
import Closure.UniqueGamesTheorem
import Closure.StackMachines

/-!
# O155 reader C, `reading_ugc` and `reading_ugc_conjecture`: the fixed interfaces (run 2026-12-05T0028Z)

Reader C's map is `φ ↦ toVecC e (construct (encFormula (toFrozenC φ)))`, computed by `InC` (reader C's `encCNF3`
to OpenAI's formula word) ; the frozen machine (`gameBits`) ; an output converter `ConvC` to reader C's `encUG s`.
Reader C's conjecture reading has the same type minus the shape conjuncts, so one converter serves both.
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target
open OAI.UniqueGamesTheorem.BinaryFormula

namespace UGC

/-- Reader C's literal as a frozen literal (`litTrue a l ↔ a l.var ≠ l.neg`, so `positive = !neg`). -/
def litC (l : ReaderC.PLit) : Literal := ⟨l.var, !l.neg⟩

def clC (C : ReaderC.Clause3) : Clause := #v[litC C.l1, litC C.l2, litC C.l3]

/-- Reader C's formula as a frozen formula. -/
def toFrozenC (φ : ReaderC.CNF3) : Formula := ⟨φ.map clC⟩

/-- **Input bridge interface for reader C**: reader C's formula word to OpenAI's formula word, polynomial on reader
C's words. -/
structure InC where
  comp : Turing.TM2ComputableInPolyTime ReaderC.encCNF3 (id : List Bool → List Bool)
    (fun φ => ClosureUGT.encFormula (toFrozenC φ))
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- Reader C's instance of a frozen game over `𝔽₂^s`: every label moved by the coordinates `e`. -/
def toVecC {q s : ℕ} (e : Fin q ≃ (Fin s → ZMod 2)) (g : Instance q) : ReaderC.UGInst (Fin s → ZMod 2) where
  n := g.vertices
  cons := g.constraints.map fun c =>
    (c.source, c.target, (e.symm.trans (ClosureUGT.tablePerm c.permutation)).trans e)

/-- **Converter interface**: frozen `gameBits` of a translation instance to reader C's `encUG s` word of
`toVecC e g`. -/
structure ConvC (q s : ℕ) (e : Fin q ≃ (Fin s → ZMod 2)) where
  F : List Bool → List Bool
  spec : ∀ g : Instance q, Integration.TranslationTarget.IsTranslationInstance e g →
    F (Foundations.Complexity.gameBits g) = ReaderC.encUG s (toVecC e g)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end UGC
