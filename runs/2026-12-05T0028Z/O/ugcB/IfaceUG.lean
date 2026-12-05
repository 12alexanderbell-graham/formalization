import Closure.UGBDef
import Closure.UniqueGamesTheorem
import Closure.StackMachines

/-!
# O155 reader B, `reading_ugc` and `reading_ugc_conjecture`: the fixed interfaces (run 2026-12-05T0028Z)

Closure plan: `f = conv.F ∘ (gameBits ∘ R.construct) ∘ InB.T` with reader B's input bridge `InB.T`, OpenAI's frozen
`BinaryGapReduction ε δ` (`theorem11`) and a converter from the frozen unary `gameBits g` to reader B's binary word
of the same game:

* `ConvConj q`: to `encUGWith (finRange (q+1)) (encNat ∘ val) (toConj g)` (reader B's general-alphabet reading;
  the frozen permutation tables unchanged);
* `ConvUG q s e`: to `encUGVec s (toVecG e g)` (reader B's 𝔽₂^s reading: labels moved to `𝔽₂^s` through the frozen
  coordinates `e`, so a frozen translation instance stays a translation instance).
-/

open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations.Target

namespace UGB

/-- Reader B's instance of a frozen game over the alphabet `Fin (q+1)`, with the frozen permutations. -/
def toConj {q : ℕ} (g : Instance (q + 1)) : ReaderB.UGInstance (Fin (q + 1)) where
  n := g.vertices
  cons := g.constraints.map fun c => (c.source, c.target, ClosureUGT.tablePerm c.permutation)
  cons_ne := by simpa using g.nonempty

/-- Reader B's instance of a frozen game over `𝔽₂^s`: every label moved by the coordinates `e`. -/
def toVecG {q s : ℕ} (e : Fin q ≃ ReaderB.Vec s) (g : Instance q) : ReaderB.UGInstance (ReaderB.Vec s) where
  n := g.vertices
  cons := g.constraints.map fun c =>
    (c.source, c.target, (e.symm.trans (ClosureUGT.tablePerm c.permutation)).trans e)
  cons_ne := by simpa using g.nonempty

/-- **Converter interface (general alphabet)**: frozen `gameBits` to reader B's `encUGWith` word of `toConj g`,
polynomial on every word. -/
structure ConvConj (q : ℕ) where
  F : List Bool → List Bool
  spec : ∀ g : Instance (q + 1), F (Foundations.Complexity.gameBits g) =
    ReaderB.encUGWith (List.finRange (q + 1)) (fun x => ReaderB.encNat x.val) (toConj g)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

/-- **Converter interface (𝔽₂^s)**: frozen `gameBits` of a translation instance to reader B's `encUGVec` word of
`toVecG e g`, polynomial on every word. -/
structure ConvUG (q s : ℕ) (e : Fin q ≃ ReaderB.Vec s) where
  F : List Bool → List Bool
  spec : ∀ g : Instance q, Integration.TranslationTarget.IsTranslationInstance e g →
    F (Foundations.Complexity.gameBits g) = ReaderB.encUGVec s (toVecG e g)
  comp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) F
  fin : ∀ k, Finite (comp.tm.Γ k)

end UGB
