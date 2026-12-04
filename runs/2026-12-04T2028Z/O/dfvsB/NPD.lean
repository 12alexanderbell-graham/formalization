import Closure.PairCode
import Closure.UGamesBridgeCL
import ComparatorChallenges.DirectedFeedback

/-!
# O155 reader B, DFVS: reader B's NP is inside OpenAI's DFVS-challenge NP (run 2026-12-04T2028Z)

OpenAI's `DirectedFeedback.NPVerifier` reads `pairBits (x, c) = 1^|x| 0 ++ x ++ c`; reader B's verifiers read
`encPair (x, c) = x.flatMap (fun b => [b, b]) ++ [true, false] ++ c`. Run 0828Z's `PairCode` machine translates
the first into the second (`pairF_code`), as `UGamesNP.inNP_B` did for OpenAI's Cook–Levin verifiers; composed
with reader B's verifier it is an OpenAI verifier with the same polynomial certificate bound.
-/

open Turing OAI

namespace DFVSB

/-- OpenAI's DFVS verifier pair code to reader B's `encPair`. -/
noncomputable def pairD : TM2ComputableInPolyTime DirectedFeedback.pairBits ReaderB.encPair
    (id : List Bool × List Bool → List Bool × List Bool) :=
  TM2Transducer.ofWord (PairCode.computable (fun b => [b, b]) [true, false] 2 (fun b => by simp))
    fun p => by
      simp only [DirectedFeedback.pairBits, DirectedFeedback.natBits, id]
      rw [PairCode.pairF_code]
      rfl

theorem pairD_finite : ∀ k, Finite (pairD.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

/-- **Reader B's NP is inside the DFVS challenge's NP.** -/
theorem inNP_D (L : List Bool → Prop) (h : ReaderB.InNP L) : DirectedFeedback.InNP L := by
  obtain ⟨V, q, ⟨M, hM⟩, hq⟩ := h
  refine ⟨{ witnessBound := q
            verify := V
            computation := TM2Compose.Poly'.compPoly pairD M
            finiteAlphabet := UGamesBridgeCL.compPoly_finite pairD M pairD_finite hM }, fun x => ?_⟩
  exact hq x

end DFVSB

#print axioms DFVSB.inNP_D
