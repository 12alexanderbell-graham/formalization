import Closure.UGBDef
import Closure.UniqueGamesTheorem
import Closure.StackMachines

/-!
# O155 reader A, `reading_ugc` and `reading_ugc_conjecture`: the fixed interfaces (run 2026-12-05T0028Z)

Closure plan: reader A's map is `φ ↦ transA e (construct (encFormula (toFrozenA φ)))` (run 0628Z's `ClosureUGT`), computed
by `inA` (reader A's `encFormula3` to OpenAI's formula word) ; frozen machine (`gameBits`) ; an output converter to
reader A's binary word (`encUGF2`, resp. `encUGFin`).
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target

namespace UGA

/-- **Input bridge interface for reader A**: reader A's formula word to OpenAI's formula word, polynomial on reader
A's words. -/
structure InA where
  comp : Turing.TM2ComputableInPolyTime ReaderA.encFormula3 (id : List Bool → List Bool)
    (fun φ => ClosureUGT.encFormula (ClosureUGT.toFrozenA φ))
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- Reader A's instance of a frozen game over `Fin (q+1)`, with the frozen permutations. -/
def toConjA {q : ℕ} (g : Instance (q + 1)) : ReaderA.UGInst (Fin (q + 1)) where
  n := g.vertices
  cons := g.constraints.map fun c => (c.source, c.target, ClosureUGT.tablePerm c.permutation)
  cons_ne_nil := by simpa using g.nonempty

/-- **Converter interface (general alphabet)**: frozen `gameBits` to reader A's `encUGFin (q+1)` word of `toConjA g`. -/
structure ConvAConj (q : ℕ) where
  F : List Bool → List Bool
  spec : ∀ g : Instance (q + 1), F (Foundations.Complexity.gameBits g) = ReaderA.encUGFin (q + 1) (toConjA g)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Converter interface (𝔽₂^s)**: frozen `gameBits` of a translation instance to reader A's `encUGF2 s` word of
`ClosureUGT.transA e g`. -/
structure ConvA (q s : ℕ) (e : Fin q ≃ ReaderA.F2Vec s) where
  F : List Bool → List Bool
  spec : ∀ g : Instance q, Integration.TranslationTarget.IsTranslationInstance e g →
    F (Foundations.Complexity.gameBits g) = ReaderA.encUGF2 s (ClosureUGT.transA e g)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end UGA
