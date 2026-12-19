import Mathlib
import Readings.Steinitz
import Closure.Chobanyan
import ComparatorChallenges.SteinitzBergstrom

/-! # Target O, O26 (Steinitz–Bergström): the readers' same-constant readings (run 2026-12-19T0827Z)

"The constant in Theorem 1.1 also suffices here", read by every reader as: every constant valid for the signed-prefix
bound (Theorem 1.1) is valid for the Steinitz bound (Theorem 1.2). That is Chobanyan's transference
(`Closure.Chobanyan`, `Chobanyan.transfer`), proved outright: readers A and C need no frozen statement; reader B's
reading also asserts Theorem 1.1, taken from the frozen `OAI.EuclideanSteinitzBergstrom.main` (`type_of%`). -/

namespace TargetO.SteinitzTransfer

theorem A_same : type_of% @ReaderA.reading_thm_1_2_same_constant := by
  intro C hS d N hd hN v hv h0
  refine Chobanyan.transfer v h0 (C * Real.sqrt d) fun π => ?_
  obtain ⟨ε, he, hb⟩ := hS d N hd hN (fun i => v (π i)) (fun i => hv (π i))
  exact ⟨ε, fun i => (he i).symm, hb⟩

theorem C_same : type_of% @ReaderC.reading_same_constant_steinitz := by
  intro C hS d N hd hN v hv h0
  refine Chobanyan.transfer v h0 (C * Real.sqrt d) fun π => ?_
  obtain ⟨ε, he, hb⟩ := hS d N hd hN (fun i => v (π i)) (fun i => hv (π i))
  exact ⟨ε, he, hb⟩

theorem B_transfer_only (C : ℝ) (hS : ReaderB.SigningBound C) : ReaderB.SteinitzBound C := by
  intro d N hd hN v hv h0
  refine Chobanyan.transfer v h0 (C * Real.sqrt d) fun π => ?_
  obtain ⟨ε, he, hb⟩ := hS d N hd hN (fun i => v (π i)) (fun i => hv (π i))
  exact ⟨ε, he, hb⟩

theorem B_transfers : (type_of% @OAI.EuclideanSteinitzBergstrom.main) →
    (type_of% @ReaderB.readingConstantTransfers) := by
  rintro ⟨C, hs, -⟩
  refine ⟨C, fun d N hd hN v hv => ?_, B_transfer_only⟩
  obtain ⟨ε, he, hb⟩ := hs d N hd hN v hv
  exact ⟨ε, fun i => (he i).symm, hb⟩

end TargetO.SteinitzTransfer

#print axioms TargetO.SteinitzTransfer.A_same
#print axioms TargetO.SteinitzTransfer.C_same
#print axioms TargetO.SteinitzTransfer.B_transfers
