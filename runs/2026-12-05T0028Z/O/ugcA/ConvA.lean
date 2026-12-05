import Closure.UGAConvConj
import Closure.UGAConvUG
import Closure.TM2Compose
import Closure.UGamesBridgeCL

/-!
# O155 reader A, Unique Games: the output converters (run 2026-12-05T0028Z)

`ubA 0 ∘ FconjA q` and `ubA 0 ∘ FugcA e`: a finite-state transducer from OpenAI's unary `gameBits` to a pair stream (`ConvAConj.lean`, `ConvAUG.lean`), then
the counting machine `ubAComp` (`ConvAMachine.lean`) that writes every unary count in reader A's binary `encNat`.
-/

namespace UGA

/-- **The converter for reader A's general-alphabet reading.** -/
noncomputable def convAConj (q : ℕ) : ConvAConj q where
  F := ubA 0 ∘ FconjA q
  spec g := ubA_FconjA g
  comp := TM2Compose.Poly'.compPoly (FconjAComp q) ubAComp
  fin := UGamesBridgeCL.compPoly_finite (FconjAComp q) ubAComp (FconjAComp_fin q) ubAComp_fin

/-- **The converter for reader A's 𝔽₂^s reading.** -/
noncomputable def convA (q s : ℕ) (e : Fin q ≃ ReaderA.F2Vec s) : ConvA q s e where
  F := ubA 0 ∘ FugcA e
  spec g ht := ubA_FugcA e g ht
  comp := TM2Compose.Poly'.compPoly (FugcAComp e) ubAComp
  fin := UGamesBridgeCL.compPoly_finite (FugcAComp e) ubAComp (FugcAComp_fin e) ubAComp_fin

end UGA

#print axioms UGA.convAConj
#print axioms UGA.convA
