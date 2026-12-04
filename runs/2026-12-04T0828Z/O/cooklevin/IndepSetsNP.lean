import Closure.CookLevinFrozen
import Closure.PairCode
import Closure.FiniteAlphabet
import Closure.IndepSets

/-!
# O105, reader A's NP-hardness reading closed (Cook–Levin link)

Reader A's `reading_abstract_distinguish_np_hard` (abstract of the independent-sets paper: for every
`0 < δ < 1/3` every NP language reduces in polynomial time to "three-colorable vs. every independent set below
`δ n`") was recorded as a judgment link: Cook–Levin is cited by the paper and has no statement in the frozen
challenge. It is closed here with no named bridge:

1. `inNP_A`: reader A's `InNP` (verifier on `pairEncode x w = x.flatMap [true, ·] ++ [false, false] ++ w`, any
   work alphabets) is OpenAI's `CookLevin.InNP` (verifier on `pairBits`, finite alphabets): `PairCode`
   translates the pair code, `FiniteAlphabet.exists_finite` (run 2026-12-04T0428Z) makes the alphabets finite;
2. `CookLevinFrozen.cookLevin_is`: OpenAI's own Cook–Levin (BinPacking library) composed with the unary-to-binary
   translator, into the frozen `formulaBits`;
3. the frozen `mainTheoremReal` and run 0228Z's `stripA_proved` (frozen graph code to reader A's matrix code),
   as in `closure_A_reading_thm_main`.

The only `sorry` the closure rests on is the frozen `mainTheoremReal`'s, which the replay replaces by
OpenAI's proof (O-indepsets PASSED, run 47262209222).
-/

open OAI OAI.BinPackingGames.Foundations Turing TM2Compose

namespace IndepSetsNP

/-- A computation with output code `eb` is a word computation of `eb ∘ f`. -/
def toWord {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime ea (id : List Bool → List Bool) (eb ∘ f) :=
  { toTM2ComputableAux := h.toTM2ComputableAux, time := h.time, outputsFun := h.outputsFun }

/-- Reader A's per-bit code and end marker of the first component. -/
def eA (b : Bool) : List Bool := [true, b]
def mkA : List Bool := [false, false]

/-- OpenAI's verifier pair code to reader A's `pairEncode`, in polynomial time. -/
noncomputable def pairA : TM2ComputableInPolyTime Complexity.CookLevin.pairBits
    (id : List Bool → List Bool) (fun p : List Bool × List Bool => ReaderA.pairEncode p.1 p.2) :=
  TM2Transducer.ofWord (PairCode.computable eA mkA 2 (fun b => by simp [eA])) fun p => by
    simp only [Complexity.CookLevin.pairBits, Complexity.encodeWord, id]
    rw [PairCode.pairF_code]
    rfl

theorem pairA_finite : ∀ k, Finite (pairA.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

/-- **Reader A's NP is contained in OpenAI's NP** (same verifier after the pair-code translation, same
witness bound). -/
theorem inNP_A (L : Set (List Bool)) (h : ReaderA.InNP L) :
    Complexity.CookLevin.InNP (fun x => x ∈ L) := by
  obtain ⟨V, ⟨hV⟩, q, hq⟩ := h
  obtain ⟨M, hM⟩ := FiniteAlphabet.exists_finite hV
  have hC := CookLevinFrozen.compPoly_finite pairA M pairA_finite hM
  refine ⟨{ witnessBound := q
            verify := fun p => V (ReaderA.pairEncode p.1 p.2)
            computation := Poly'.compPoly pairA M
            finiteAlphabet := fun k => @Fintype.ofFinite _ (hC k) }, fun x => ?_⟩
  rw [hq x]
  rfl

/-- **Closure of reader A's `reading_abstract_distinguish_np_hard`, no named bridge.** -/
theorem closure_A_reading_abstract_distinguish_np_hard :
    type_of% @ReaderA.reading_abstract_distinguish_np_hard := by
  intro δ hδ0 hδ1 L hL
  obtain ⟨R⟩ := OAI.LargeIndependentSets.mainTheoremReal δ hδ0 hδ1
  obtain ⟨r, c, -, hr⟩ := CookLevinFrozen.cookLevin_is (fun x => x ∈ L) (inNP_A L hL)
  obtain ⟨hS⟩ := IndepSetsClosure.stripA_proved
  let M := Poly'.compPoly (Poly'.compPoly (toWord c) R.computation) hS
  refine ⟨IndepSetsClosure.matrixBits ∘ R.reduce ∘ (OAI.LargeIndependentSets.formulaBits ∘ r), ⟨M⟩,
    fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine ⟨(R.reduce (OAI.LargeIndependentSets.formulaBits (r x))).vertices,
      IndepSetsClosure.toSG (R.reduce (OAI.LargeIndependentSets.formulaBits (r x))),
      (R.reduce _).nonempty, ?_, ?_⟩
    · simp [Function.comp, IndepSetsClosure.encodeGraph_toSG]
    · exact IndepSetsClosure.toSG_colorable3 _ (R.completeness _ ((hr x).1 hx))
  · refine ⟨(R.reduce (OAI.LargeIndependentSets.formulaBits (r x))).vertices,
      IndepSetsClosure.toSG (R.reduce (OAI.LargeIndependentSets.formulaBits (r x))),
      (R.reduce _).nonempty, ?_, ?_⟩
    · simp [Function.comp, IndepSetsClosure.encodeGraph_toSG]
    · intro s hs
      have h := R.soundness _ (fun h' => hx ((hr x).2 h'))
      have h1 := hs.card_le_indepNum
      have h2 := IndepSetsClosure.toSG_indepNum_le (R.reduce (OAI.LargeIndependentSets.formulaBits (r x)))
      calc (s.card : ℝ) ≤ (R.reduce (OAI.LargeIndependentSets.formulaBits (r x))).independenceNumber := by
            exact_mod_cast h1.trans h2
        _ < _ := h

end IndepSetsNP

#print axioms IndepSetsNP.inNP_A
#print axioms IndepSetsNP.closure_A_reading_abstract_distinguish_np_hard
