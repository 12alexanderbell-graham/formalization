import Closure.DFCRun
import Closure.DFCDfvs
import Closure.TM2Compose
import Closure.TM2Transducer

/-!
# O155 reader C's `reading_dfvs_main` from OpenAI's frozen DFVS theorem (run 2026-12-05T0228Z)

Reader C's thm:main of the DFVS paper: for every `A ≥ 1` there are `Yes`, `No` with `NPHardPromise Yes No` (every
language of reader C's NP maps into `Yes`/`No` by a polynomial map on words) and a polynomial `g` from EVERY word to a
pair `(digraph, k)` with the gap on `Yes ∪ No`.

* `Yes`/`No`: the words `I.bits` of OpenAI's gap instances with `dfvs ≤ k`, resp. `A k < dfvs`.
* Hardness: a language of reader C's NP is in the challenge's NP (`inNP_C`: the challenge's verifier word
  `1^|x| 0 ++ x ++ c` is translated to reader C's `encNum |x| ++ x ++ c` by a finite-state transducer to a pair
  stream and reader C's counting machine `UGC.ubCComp`); the frozen `main` at `A` gives a gap reduction `R`; the map
  is `w ↦ (R.construct w).bits`.
* `g = parseD`: the lenient decoder (`Machine.lean`, `Run.lean`), then `UGC.ubCComp`; on `I.bits` it returns
  `(toC I.graph, I.k)` (`parseD_bits`), whose DFVS is OpenAI's (`dfvs_toC`).
-/

open Turing OAI OAI.DirectedFeedback UGB

namespace DFC

noncomputable def retypeOut {α β β' : Type} {ea : α → List Bool} {eb : β → List Bool} {eb' : β' → List Bool}
    {g : α → β} {f : α → β'} (h : TM2ComputableInPolyTime ea eb g) (hg : ∀ a, eb (g a) = eb' (f a)) :
    TM2ComputableInPolyTime ea eb' f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := by
    have := h.outputsFun a
    rw [hg] at this
    exact this

theorem cfin {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-! ## The decoder's output -/

/-- The lenient parse as reader C's pair. -/
def parseD (w : List Bool) : ReaderC.DGraph × ℕ := (⟨parseN w, parseA w⟩, parseK w)

theorem arcsP_length : ∀ (j : ℕ) (x : List Bool), (arcsP j x).1.length = j
  | 0, _ => rfl
  | j + 1, x => by simp [arcsP, arcsP_length j]

theorem ubC_arcs : ∀ (A : List (ℕ × ℕ)) (w : List Bool),
    UGC.ubC 0 (arcsS A ++ w) = A.flatMap (fun a => ReaderC.encNum a.1 ++ ReaderC.encNum a.2) ++ UGC.ubC 0 w
  | [], w => by simp [arcsS]
  | a :: A, w => by
    have := ubC_arcs A w
    simp only [arcsS] at this ⊢
    simp only [List.flatMap_cons, List.append_assoc, UGC.ubC_tk, this]

theorem ubC_tk1 (n : ℕ) : UGC.ubC 0 (tk n) = ReaderC.encNum n := by
  simpa [UGC.ubC_nil] using UGC.ubC_tk n []

theorem ub_streamD (w : List Bool) : UGC.ubC 0 (streamD w) = ReaderC.encDGraphK (parseD w) := by
  simp only [streamD, List.append_assoc, UGC.ubC_tk, ubC_arcs, ubC_tk1]
  have hm : parseM w = (parseA w).length := by simp [parseA, arcsP_length]
  simp [ReaderC.encDGraphK, ReaderC.encDGraph, parseD, hm, List.append_assoc]

/-- **The decoder `g`: every word to reader C's pair code, in polynomial time.** -/
noncomputable def gComp : TM2ComputableInPolyTime (id : List Bool → List Bool) ReaderC.encDGraphK parseD :=
  retypeOut (TM2Compose.Poly'.compPoly comp UGC.ubCComp) (fun w => ub_streamD w)

theorem gComp_fin : ∀ k, Finite (gComp.tm.Γ k) := cfin _ _ comp_fin UGC.ubCComp_fin

/-! ## On OpenAI's gap-instance words -/

theorem blk_rep : ∀ (a : ℕ) (r : List Bool), blk (List.replicate a true ++ false :: r) = (a, r)
  | 0, r => by simp [blk]
  | a + 1, r => by simp [List.replicate_succ, blk, blk_rep a r]

theorem blk_nat (a : ℕ) (r : List Bool) : blk (natBits a ++ r) = (a, r) := by
  simpa [natBits, List.append_assoc] using blk_rep a r

theorem skip_names : ∀ (L : List ℕ) (r : List Bool), skipB L.length (L.flatMap natBits ++ r) = r
  | [], r => by simp [skipB]
  | a :: L, r => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, skipB, blk_nat]
    exact skip_names L r

theorem arcs_nat : ∀ (A : List (ℕ × ℕ)) (r : List Bool),
    arcsP A.length ((A.flatMap fun e => [e.1, e.2]).flatMap natBits ++ r) = (A, r)
  | [], r => by simp [arcsP]
  | a :: A, r => by
    simp only [List.length_cons, List.flatMap_cons, List.flatMap_append, List.append_assoc, arcsP]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, blk_nat,
      List.nil_append]
    rw [arcs_nat A r]

theorem parseD_bits (I : GapInstance) : parseD I.bits = (toC I.graph, I.k) := by
  have hE : I.graph.arcs.flatMap (fun e => [e.1.val, e.2.val]) =
      (I.graph.arcs.map fun e => (e.1.val, e.2.val)).flatMap (fun e => [e.1, e.2]) := by
    simp [List.flatMap_map]
  have hw : I.bits = natBits I.k ++ (natBits I.graph.n ++ ((List.range I.graph.n).flatMap natBits ++
      (natBits (I.graph.arcs.map fun e => (e.1.val, e.2.val)).length ++
      (((I.graph.arcs.map fun e => (e.1.val, e.2.val)).flatMap (fun e => [e.1, e.2])).flatMap natBits ++ [])))) := by
    simp only [GapInstance.bits, Digraph.bits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, List.length_map, hE]
  have hn : parseN I.bits = I.graph.n := by simp [parseN, hw, blk_nat]
  have hr : restM I.bits = natBits (I.graph.arcs.map fun e => (e.1.val, e.2.val)).length ++
      (((I.graph.arcs.map fun e => (e.1.val, e.2.val)).flatMap (fun e => [e.1, e.2])).flatMap natBits ++ []) := by
    rw [restM, hn, hw]
    simp only [blk_nat]
    have := skip_names (List.range I.graph.n) (natBits (I.graph.arcs.map fun e => (e.1.val, e.2.val)).length ++
      (((I.graph.arcs.map fun e => (e.1.val, e.2.val)).flatMap (fun e => [e.1, e.2])).flatMap natBits ++ []))
    simpa using this
  have hm : parseM I.bits = (I.graph.arcs.map fun e => (e.1.val, e.2.val)).length := by
    rw [parseM, hr, blk_nat]
  have ha : parseA I.bits = I.graph.arcs.map fun e => (e.1.val, e.2.val) := by
    rw [parseA, hm, hr, blk_nat]; simp only; rw [arcs_nat]
  have hk : parseK I.bits = I.k := by simp [parseK, hw, blk_nat]
  simp [parseD, hn, ha, hk, toC]

/-! ## Reader C's NP inside the challenge's NP -/

def δp : Bool → Bool → Bool × List Bool
  | false, true => (false, [true, true])
  | false, false => (true, [true, false])
  | true, b => (true, [false, b])

def finp : Bool → List Bool := fun _ => []

theorem runT_copy : ∀ y : List Bool, StackMachines.runT δp finp true y = lits y
  | [] => by simp [finp, lits]
  | b :: y => by simp [δp, runT_copy y, lits]

theorem runT_len : ∀ (a : ℕ) (y : List Bool),
    StackMachines.runT δp finp false (List.replicate a true ++ false :: y) = tk a ++ lits y
  | 0, y => by simp [δp, runT_copy, tk]
  | a + 1, y => by simp [List.replicate_succ, δp, runT_len a y, tk]

noncomputable def pairC : TM2ComputableInPolyTime pairBits ReaderC.encPair
    (id : List Bool × List Bool → List Bool × List Bool) :=
  TM2Transducer.ofWord (TM2Compose.Poly'.compPoly
      (StackMachines.transducer δp finp false 2 (fun q b => by cases q <;> cases b <;> simp [δp])
        (fun q => by simp [finp])) UGC.ubCComp) fun p => by
    simp only [Function.comp, pairBits, natBits, List.append_assoc, List.singleton_append, id, List.cons_append]
    rw [runT_len, UGC.ubC_tk, List.nil_append, ← List.append_nil (lits (p.1 ++ p.2)), UGC.ubC_lits, UGC.ubC_nil,
      List.append_nil]
    simp [ReaderC.encPair]

theorem pairC_fin : ∀ k, Finite (pairC.tm.Γ k) :=
  cfin _ _ (fun _ => by change Finite Bool; infer_instance) UGC.ubCComp_fin

/-- **Reader C's NP is inside the DFVS challenge's NP.** -/
theorem inNP_C (L : Set (List Bool)) (h : ReaderC.InNP L) : InNP (fun w => w ∈ L) := by
  obtain ⟨V, q, hq, ⟨M, hM⟩⟩ := h
  refine ⟨{ witnessBound := q
            verify := V
            computation := TM2Compose.Poly'.compPoly pairC M
            finiteAlphabet := cfin pairC M pairC_fin hM }, fun x => ?_⟩
  exact hq x

/-! ## The closure -/

/-- **Reader C's thm:main of the DFVS paper**, from the frozen `main`. -/
theorem closure_C_dfvs_main (hmain : MainStatement) : type_of% @ReaderC.reading_dfvs_main := by
  intro A hA
  refine ⟨{w | ∃ I : GapInstance, w = I.bits ∧ I.graph.dfvs ≤ I.k},
    {w | ∃ I : GapInstance, w = I.bits ∧ A * (I.k : ℝ) < (I.graph.dfvs : ℝ)}, ?_, parseD, ⟨gComp, gComp_fin⟩, ?_⟩
  · intro L hL
    obtain ⟨R⟩ := hmain A hA (fun w => w ∈ L) (inNP_C L hL)
    refine ⟨fun w => (R.construct w).bits,
      ⟨retypeOut R.computation (f := fun w => (R.construct w).bits) (fun _ => rfl), R.finiteAlphabet⟩,
      fun w => ⟨fun h => ⟨_, rfl, R.completeness w h⟩, fun h => ⟨_, rfl, R.soundness w h⟩⟩⟩
  · intro w hw
    obtain ⟨I, rfl⟩ : ∃ I : GapInstance, w = I.bits := by
      rcases hw with ⟨I, h, -⟩ | ⟨I, h, -⟩ <;> exact ⟨I, h⟩
    rw [parseD_bits]
    refine ⟨toC_WF _, I.k_pos, ?_, ?_⟩
    · rintro ⟨J, hJ, h⟩
      have e := congrArg parseD hJ
      rw [parseD_bits, parseD_bits, Prod.mk.injEq] at e
      rw [e.1, e.2, dfvs_toC]; exact_mod_cast h
    · rintro ⟨J, hJ, h⟩
      have e := congrArg parseD hJ
      rw [parseD_bits, parseD_bits, Prod.mk.injEq] at e
      rw [e.1, e.2, dfvs_toC]; exact h

end DFC

#print axioms DFC.gComp
#print axioms DFC.inNP_C
#print axioms DFC.closure_C_dfvs_main
