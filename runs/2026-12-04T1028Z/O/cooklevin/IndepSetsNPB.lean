import Closure.IndepSetsNP
import Closure.PairCodeBin
import Closure.TM2Transducer
import Closure.TransB

/-!
# O105, reader B's NP-hardness reading closed (Cook–Levin link, binary length header)

Reader B's `reading_abstract_distinguish` (the paper's abstract: for every `0 < δ < 1/3`, distinguishing
three-colourable graphs from graphs with independence ratio below `δ` is NP-hard, as a promise problem under
polynomial-time Karp reductions from every language in reader B's NP) was left open by run 2026-12-04T0828Z:
reader B's verifiers read `pairEnc x w = encNat |x| ++ x ++ w`, a binary length header (least significant digit
first), which `PairCode` does not produce. Closed here with no named bridge:

1. `pairB`: `PairCodeBin.lsbF` turns OpenAI's verifier pair code `1^|x| 0 x w` into `pairEnc x w`;
2. `inNP_B`: reader B's `InNP` is contained in OpenAI's `CookLevin.InNP`;
3. `CookLevinFrozen.cookLevin_is` (OpenAI's Cook–Levin, frozen `formulaBits`), the frozen `mainTheoremReal`,
   and run 0228Z's `outB_proved` (frozen graph code to reader B's `NGraph.encode`).

The only `sorry` the closure rests on is the frozen `mainTheoremReal`'s, which the replay replaces by OpenAI's
proof.
-/

open OAI OAI.BinPackingGames.Foundations Turing TM2Compose IndepSetsClosure

namespace IndepSetsNPB

theorem pairBits_eq (x w : List Bool) :
    Complexity.CookLevin.pairBits (x, w) = List.replicate x.length true ++ false :: (x ++ w) := by
  simp [Complexity.CookLevin.pairBits, Complexity.encodeWord]

theorem lsb_pair (p : List Bool × List Bool) :
    PairCodeBin.lsbF (Complexity.CookLevin.pairBits p) = ReaderB.pairEnc p.1 p.2 := by
  obtain ⟨x, w⟩ := p
  rw [pairBits_eq, PairCodeBin.lsb_code]
  simp [ReaderB.pairEnc, ReaderB.encNat, Nat.size_eq_bits_len]

/-- OpenAI's verifier pair code to reader B's `pairEnc`, in polynomial time. -/
noncomputable def pairB : TM2ComputableInPolyTime Complexity.CookLevin.pairBits
    (id : List Bool → List Bool) (fun p : List Bool × List Bool => ReaderB.pairEnc p.1 p.2) :=
  TM2Transducer.ofWord PairCodeBin.lsb_computable fun p => by simpa using lsb_pair p

theorem pairB_finite : ∀ k, Finite (pairB.tm.Γ k) := fun k => PairCodeBin.lsb_finite k

/-- **Reader B's NP is contained in OpenAI's NP** (same verifier after the pair-code translation, same
witness bound). -/
theorem inNP_B (L : Set (List Bool)) (h : ReaderB.InNP L) :
    Complexity.CookLevin.InNP (fun x => x ∈ L) := by
  obtain ⟨q, V, ⟨hV⟩, hq⟩ := h
  obtain ⟨M, hM⟩ := FiniteAlphabet.exists_finite hV
  have hC := CookLevinFrozen.compPoly_finite pairB M pairB_finite hM
  refine ⟨{ witnessBound := q
            verify := fun p => V (ReaderB.pairEnc p.1 p.2)
            computation := Poly'.compPoly pairB M
            finiteAlphabet := fun k => @Fintype.ofFinite _ (hC k) }, fun x => ?_⟩
  exact hq x

/-- **Closure of reader B's `reading_abstract_distinguish`, no named bridge.** -/
theorem closure_B_reading_abstract_distinguish : type_of% @ReaderB.reading_abstract_distinguish := by
  intro δ h0 h1 L hL
  obtain ⟨R⟩ := OAI.LargeIndependentSets.mainTheoremReal δ h0 h1
  obtain ⟨r, c, -, hr⟩ := CookLevinFrozen.cookLevin_is (fun x => x ∈ L) (inNP_B L hL)
  obtain ⟨hO⟩ := TransBProof.outB_proved
  let M := Poly'.compPoly (Poly'.compPoly (IndepSetsNP.toWord c) R.computation) hO
  refine ⟨ReaderB.NGraph.encode ∘ (toNB ∘ R.reduce ∘ (OAI.LargeIndependentSets.formulaBits ∘ r)),
    ⟨IndepSetsNP.toWord M⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine ⟨toNB (R.reduce (OAI.LargeIndependentSets.formulaBits (r x))), rfl, ?_⟩
    obtain ⟨col, hcol⟩ := R.completeness _ ((hr x).1 hx)
    exact ⟨SimpleGraph.Coloring.mk col fun {u v} h => hcol u v h⟩
  · refine ⟨toNB (R.reduce (OAI.LargeIndependentSets.formulaBits (r x))), rfl, ?_⟩
    have h := R.soundness _ (fun h' => hx ((hr x).2 h'))
    have := toSG_indepNum_le (R.reduce (OAI.LargeIndependentSets.formulaBits (r x)))
    show ((toNB (R.reduce _)).toSimpleGraph.indepNum : ℝ) < δ * (R.reduce _).vertices
    have e : (toNB (R.reduce (OAI.LargeIndependentSets.formulaBits (r x)))).toSimpleGraph =
        toSG (R.reduce (OAI.LargeIndependentSets.formulaBits (r x))) := rfl
    rw [e]
    calc ((toSG _).indepNum : ℝ) ≤ (R.reduce (OAI.LargeIndependentSets.formulaBits (r x))).independenceNumber := by
          exact_mod_cast this
      _ < _ := h

end IndepSetsNPB

#print axioms IndepSetsNPB.inNP_B
#print axioms IndepSetsNPB.closure_B_reading_abstract_distinguish
