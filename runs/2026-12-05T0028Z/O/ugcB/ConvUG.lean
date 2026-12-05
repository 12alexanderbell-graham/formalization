import Closure.UGBMachine
import Closure.UGBTransC
import Closure.TM2Compose
import Closure.UGamesBridgeCL

/-!
# O155 reader B, Unique Games: the two output converters (run 2026-12-05T0028Z)

`ub 0 ∘ Fconj` and `ub 0 ∘ Fugc e`: a finite-state transducer from OpenAI's unary `gameBits` to a pair stream
(`TransUG.lean`, `TransUGC.lean`), then the counting machine `ubComp` (`UBMachine.lean`, `2X² + 11X + 6` steps on
every word) that writes every unary count in reader B's binary `encNat`.
-/

namespace UGB

/-- **The converter for reader B's general-alphabet reading.** -/
noncomputable def convConj (q : ℕ) : ConvConj q where
  F := ub 0 ∘ Fconj
  spec g := ub_Fconj g
  comp := TM2Compose.Poly'.compPoly FconjComp ubComp
  fin := UGamesBridgeCL.compPoly_finite FconjComp ubComp FconjComp_fin ubComp_fin

/-- **The converter for reader B's 𝔽₂^s reading.** -/
noncomputable def convUG (q s : ℕ) (e : Fin q ≃ ReaderB.Vec s) : ConvUG q s e where
  F := ub 0 ∘ Fugc e
  spec g ht := ub_Fugc e g ht
  comp := TM2Compose.Poly'.compPoly (FugcComp e) ubComp
  fin := UGamesBridgeCL.compPoly_finite (FugcComp e) ubComp (FugcComp_fin e) ubComp_fin

end UGB

#print axioms UGB.convConj
#print axioms UGB.convUG
