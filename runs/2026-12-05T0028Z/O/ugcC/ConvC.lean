import Closure.UGCConvUG
import Closure.TM2Compose
import Closure.UGamesBridgeCL

/-!
# O155 reader C, Unique Games: the output converter (run 2026-12-05T0028Z)

`ubC 0 ∘ FugcC e`: a finite-state transducer from OpenAI's unary `gameBits` to a pair stream (`ConvCUG.lean`), then
the counting machine `ubCComp` (`ConvCMachine.lean`) that writes every unary count in reader C's big-endian `encNum`.
One converter serves both of reader C's readings (same output type).
-/

namespace UGC

/-- **The converter for reader C's 𝔽₂^s readings.** -/
noncomputable def convC (q s : ℕ) (e : Fin q ≃ (Fin s → ZMod 2)) : ConvC q s e where
  F := ubC 0 ∘ FugcC e
  spec g ht := ubC_FugcC e g ht
  comp := TM2Compose.Poly'.compPoly (FugcCComp e) ubCComp
  fin := UGamesBridgeCL.compPoly_finite (FugcCComp e) ubCComp (FugcCComp_fin e) ubCComp_fin

end UGC

#print axioms UGC.convC
