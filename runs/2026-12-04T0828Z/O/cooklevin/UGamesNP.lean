import Closure.CookLevinFrozen
import Closure.PairCode
import Readings.ugames

/-!
# O155: Cook–Levin in readers A's and B's models, to the frozen Unique Games 3SAT

Every "implies P = NP" reading of O155 (Max-Cut main, VC hardness and 2 − ε, Min-UnCut C-approximation, DFVS)
needs: every language in the reader's NP reduces in polynomial time to the frozen 3SAT. Readers A and B write
NP with polynomial-time verifiers (finite alphabets) on pair codes `x.flatMap e ++ mk ++ w`
(A: `e b = [true, b]`, `mk = [false]`; B: `e b = [b, b]`, `mk = [true, false]`). `PairCode` translates OpenAI's
verifier pair code into each, so the reader's NP is OpenAI's `CookLevin.InNP` (`inNP_A`, `inNP_B`), and
`CookLevinFrozen.cookLevin_ugt` gives the reduction (`cookLevin_A`, `cookLevin_B`). Reader C's pair code
(Elias-gamma length header) needs a binary-header variant (open).
-/

open OAI OAI.BinPackingGames.Foundations Turing TM2Compose

namespace UGamesNP

/-- OpenAI's verifier pair code to reader A's `encBoolPair`. -/
noncomputable def pairA : TM2ComputableInPolyTime Complexity.CookLevin.pairBits ReaderA.encBoolPair
    (id : List Bool × List Bool → List Bool × List Bool) :=
  TM2Transducer.ofWord (PairCode.computable (fun b => [true, b]) [false] 2 (fun b => by simp))
    fun p => by
      simp only [Complexity.CookLevin.pairBits, Complexity.encodeWord, id]
      rw [PairCode.pairF_code]
      rfl

/-- OpenAI's verifier pair code to reader B's `encPair`. -/
noncomputable def pairB : TM2ComputableInPolyTime Complexity.CookLevin.pairBits ReaderB.encPair
    (id : List Bool × List Bool → List Bool × List Bool) :=
  TM2Transducer.ofWord (PairCode.computable (fun b => [b, b]) [true, false] 2 (fun b => by simp))
    fun p => by
      simp only [Complexity.CookLevin.pairBits, Complexity.encodeWord, id]
      rw [PairCode.pairF_code]
      rfl

/-- Reader A's one-bit output code `encBool b = [b]` is OpenAI's `fun bit => [bit]`. -/
def recode {α : Type} {ea : α → List Bool} {f : α → Bool}
    (h : TM2ComputableInPolyTime ea ReaderA.encBool f) : TM2ComputableInPolyTime ea (fun b : Bool => [b]) f :=
  { toTM2ComputableAux := h.toTM2ComputableAux, time := h.time, outputsFun := h.outputsFun }

theorem pairA_finite : ∀ k, Finite (pairA.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
theorem pairB_finite : ∀ k, Finite (pairB.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

/-- **Reader A's NP is contained in OpenAI's NP.** -/
theorem inNP_A (L : Set (List Bool)) (h : ReaderA.InNP L) : Complexity.CookLevin.InNP (fun x => x ∈ L) := by
  obtain ⟨q, V, ⟨M, hM⟩, hq⟩ := h
  have hC := CookLevinFrozen.compPoly_finite pairA (recode M) pairA_finite hM
  refine ⟨{ witnessBound := q
            verify := V
            computation := Poly'.compPoly pairA (recode M)
            finiteAlphabet := fun k => @Fintype.ofFinite _ (hC k) }, fun x => ?_⟩
  exact hq x

/-- **Reader B's NP is contained in OpenAI's NP.** -/
theorem inNP_B (L : List Bool → Prop) (h : ReaderB.InNP L) : Complexity.CookLevin.InNP L := by
  obtain ⟨V, q, ⟨M, hM⟩, hq⟩ := h
  have hC := CookLevinFrozen.compPoly_finite pairB M pairB_finite hM
  refine ⟨{ witnessBound := q
            verify := V
            computation := Poly'.compPoly pairB M
            finiteAlphabet := fun k => @Fintype.ofFinite _ (hC k) }, fun x => ?_⟩
  exact hq x

/-- **Cook–Levin in reader A's model, to the frozen Unique Games 3SAT.** -/
theorem cookLevin_A (L : Set (List Bool)) (h : ReaderA.InNP L) :
    ∃ (r : List Bool → List Bool)
      (c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) r),
      (∀ k, Finite (c.tm.Γ k)) ∧ ∀ x, x ∈ L ↔ OAI.UniqueGamesTheorem.BinaryLanguage.language (r x) :=
  CookLevinFrozen.cookLevin_ugt _ (inNP_A L h)

/-- **Cook–Levin in reader B's model, to the frozen Unique Games 3SAT.** -/
theorem cookLevin_B (L : List Bool → Prop) (h : ReaderB.InNP L) :
    ∃ (r : List Bool → List Bool)
      (c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) r),
      (∀ k, Finite (c.tm.Γ k)) ∧ ∀ x, L x ↔ OAI.UniqueGamesTheorem.BinaryLanguage.language (r x) :=
  CookLevinFrozen.cookLevin_ugt _ (inNP_B L h)

end UGamesNP

#print axioms UGamesNP.cookLevin_A
#print axioms UGamesNP.cookLevin_B
