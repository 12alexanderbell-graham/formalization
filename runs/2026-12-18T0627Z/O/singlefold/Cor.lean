import Closure.SingleFold
import Closure.SingleFoldCorReaders

/-!
# O24: every reader's Corollary closed from the frozen `OAI.SingleFold.main` (run 2026-12-18T0627Z)

Frozen statement ⇒ each reader's Theorem 1.1 (`TargetO.SingleFold.{A,B,C}_thm`, run 2026-11-27T0628Z) ⇒ that
reader's Corollary (`SingleFoldCor.cor{A,B,C}`, this run).
-/

namespace TargetO.SingleFold

theorem A_cor : (type_of% @OAI.SingleFold.main) → (type_of% @ReaderA.reading_corollary) :=
  fun h => SingleFoldCor.corA (A_thm h)

theorem B_cor : (type_of% @OAI.SingleFold.main) → (type_of% @ReaderB.reading_singlefold_cor) :=
  fun h => SingleFoldCor.corB (B_thm h)

theorem C_cor : (type_of% @OAI.SingleFold.main) → (type_of% @ReaderC.reading_singlefold_corollary) :=
  fun h => SingleFoldCor.corC (C_thm h)

end TargetO.SingleFold

#print axioms TargetO.SingleFold.A_cor
#print axioms TargetO.SingleFold.B_cor
#print axioms TargetO.SingleFold.C_cor
