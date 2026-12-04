import Closure.MaxCutAIface
import Closure.MaxCutBGlue
import Closure.TM2Swap

/-!
# O155 reader A, bridge (ii) of `reading_maxcut_main`: the glue

From the interfaces of `IfaceA.lean` (`ConvA`, `NormA`), reader B's cut checker interface (`MaxCutB.Chk`), the
frozen gap reduction and reader A's α-approximation `A`, binary 3SAT is in reader A's P (`inP_of_approx`); with
the frozen `main` and `BridgeA_cookLevin`, reader A's `reading_maxcut_main` follows (`closure_A_maxcut_main`).

Reader A's machine is only specified on reader A's encodings, so it is never run on a word that is not one: it
is composed, as a typed machine, after the frozen reduction and the converter (`F1 w = encList encBool (A (toS
(construct w).graph))`, polynomial on every 3SAT word `w`). The checker needs that answer next to the frozen
encoding `G.bits`; both are functions of `w`, so the pair is built with `dup`, `keep` and the new `swap`
(`TM2Swap`): `w ↦ enc w ++ ⋯ ++ w ↦ enc (F1 w) ++ ⋯ ++ w ↦ enc w ++ ⋯ ++ F1 w ↦ enc (bits w) ++ ⋯ ++ F1 w ↦
enc (F1 w) ++ ⋯ ++ bits w`, then `norm` and `chk`.
-/

open Turing OAI OAI.OptimalMaxCut

namespace MaxCutA

/-- A machine with identity input encoding, read with its output encoding as a word function. -/
noncomputable def outId {β : Type} {eb : β → List Bool} {f : List Bool → β}
    (h : TM2ComputableInPolyTime (id : List Bool → List Bool) eb f) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (eb ∘ f) where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := h.time
  outputsFun a := h.outputsFun a

/-! ## Reader A's cuts and maximum cut on the translated graph -/

theorem cutSize_sideSet (conv : ConvA) (G : Graph) (l : List Bool) :
    (conv.toS G).cutSize ((conv.toS G).sideSet l) = G.cutSize (fun v => l.getD v.val false) := by
  rw [conv.cut_eq]
  congr 1
  funext v
  have hv : v.val < (conv.toS G).n := by rw [conv.n_eq]; exact v.isLt
  simp [ReaderA.SGraph.sideSet, hv]

theorem maxCut_toS (conv : ConvA) (G : Graph) : (conv.toS G).maxCut = G.maxCut := by
  obtain ⟨⟨cut, hcut⟩, hle⟩ := ClosureMaxCut.maxCut_spec G
  apply le_antisymm
  · refine Finset.sup_le fun T _ => ?_
    rw [conv.cut_eq]; exact hle _
  · rw [hcut]
    let T : Finset ℕ := (Finset.range (conv.toS G).n).filter
      (fun v => if h : v < G.vertices then cut ⟨v, h⟩ = true else False)
    have hT : T ∈ (Finset.range (conv.toS G).n).powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    have e : (conv.toS G).cutSize T = G.cutSize cut := by
      rw [conv.cut_eq]
      congr 1
      funext v
      have hv : v.val < (conv.toS G).n := by rw [conv.n_eq]; exact v.isLt
      by_cases hc : cut v = true
      · simp [T, hv, v.isLt, hc]
      · simp only [Bool.not_eq_true] at hc
        simp [T, hv, v.isLt, hc]
    rw [← e]
    exact Finset.le_sup (f := (conv.toS G).cutSize) hT

/-! ## Reader A's α-approximation decides binary 3SAT -/

/-- **Binary 3SAT is in reader A's P, given reader A's α-approximation algorithm, the frozen gap reduction, the
converter, the normalizer and the cut checker.** -/
theorem inP_of_approx {α : ℝ} (R : GapReduction α) (conv : ConvA) (norm : NormA)
    (chk : ∀ a b : ℕ, 0 < b → MaxCutB.Chk a b)
    (A : ReaderA.SGraph → List Bool)
    (hA : ReaderA.PolyTime ReaderA.encSGraph (ReaderA.encList ReaderA.encBool) A)
    (happ : ∀ G : ReaderA.SGraph, α * (G.maxCut : ℝ) ≤ (G.cutSize (G.sideSet (A G)) : ℝ)) :
    ReaderA.InP {w | binary3SAT w} := by
  obtain ⟨hAc, hAfin⟩ := hA
  obtain ⟨β, hβ, hdec⟩ := MaxCutB.decides_pos R
  set a := β.num.toNat
  set b := β.den
  have hb : 0 < b := β.den_pos
  let C := chk a b hb
  -- the converter as a typed machine, then reader A's machine, after the frozen reduction
  let Cv : TM2ComputableInPolyTime ScaledGraph.bits ReaderA.encSGraph (fun G => conv.toS G.graph) :=
    TM2Transducer.ofWord conv.comp conv.spec
  let M1 := outId (TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly R.computation Cv) hAc)
  have M1fin : ∀ k, Finite (M1.tm.Γ k) :=
    UGamesBridgeCL.compPoly_finite _ hAc
      (UGamesBridgeCL.compPoly_finite R.computation Cv R.finiteAlphabet conv.fin) hAfin
  let M2 := outId R.computation
  have M2fin : ∀ k, Finite (M2.tm.Γ k) := R.finiteAlphabet
  let F1 : List Bool → List Bool := ReaderA.encList ReaderA.encBool ∘
    (A ∘ ((fun G : ScaledGraph => conv.toS G.graph) ∘ R.construct))
  let Bw : List Bool → List Bool := ScaledGraph.bits ∘ R.construct
  -- the word pipeline
  let P1 := TM2Compose.Poly'.compPoly TM2Dup.dup (TM2Keep.keep M1)
  let P2 := TM2Compose.Poly'.compPoly P1 TM2Swap.swap
  let P3 := TM2Compose.Poly'.compPoly P2 (TM2Keep.keep M2)
  let P4 := TM2Compose.Poly'.compPoly P3 TM2Swap.swap
  let P5 := TM2Compose.Poly'.compPoly P4 norm.comp
  let P6 := TM2Compose.Poly'.compPoly P5 C.comp
  have bfin : ∀ k, Finite (TM2Dup.dup.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have P6fin : ∀ k, Finite (P6.tm.Γ k) := by
    refine UGamesBridgeCL.compPoly_finite _ _ ?_ C.fin
    refine UGamesBridgeCL.compPoly_finite _ _ ?_ norm.fin
    refine UGamesBridgeCL.compPoly_finite _ _ ?_ TM2Swap.swap_finite
    refine UGamesBridgeCL.compPoly_finite _ _ ?_ (TM2Keep.keep_finite _ M2fin)
    refine UGamesBridgeCL.compPoly_finite _ _ ?_ TM2Swap.swap_finite
    exact UGamesBridgeCL.compPoly_finite _ _ bfin (TM2Keep.keep_finite _ M1fin)
  let d : List Bool → Bool := fun w => C.F (norm.F (TM2Swap.swF (TM2Keep.kf Bw (TM2Swap.swF
    (TM2Keep.kf F1 (TM2Keep.enc w ++ [false, false] ++ w))))))
  let M : TM2ComputableInPolyTime (id : List Bool → List Bool) ReaderA.encBool d :=
    TM2Transducer.ofWord P6 (fun w => rfl)
  refine ⟨d, ⟨M, P6fin⟩, fun w => ?_⟩
  -- correctness
  set G := R.construct w with hG
  set l := A (conv.toS G.graph) with hl
  have hval : d w = decide (a * G.scale ≤ b * G.graph.cutSize (fun v => l.getD v.val false)) := by
    show C.F (norm.F (TM2Swap.swF (TM2Keep.kf Bw (TM2Swap.swF
      (TM2Keep.kf F1 (TM2Keep.enc w ++ [false, false] ++ w)))))) = _
    rw [TM2Keep.kf_enc, TM2Swap.swF_enc, TM2Keep.kf_enc, TM2Swap.swF_enc]
    have e1 : F1 w = ReaderA.encList ReaderA.encBool l := rfl
    have e2 : Bw w = G.bits := rfl
    rw [e1, e2, norm.spec G l]
    exact C.spec G _
  rw [Set.mem_ofPred_eq, hval, decide_eq_true_iff, ← MaxCutB.rat_test hβ]
  have hc1 : α * (G.graph.maxCut : ℝ) ≤ (G.graph.cutSize (fun v => l.getD v.val false) : ℝ) := by
    have := happ (conv.toS G.graph)
    rw [maxCut_toS, cutSize_sideSet] at this
    exact this
  have hc2 : (G.graph.cutSize (fun v => l.getD v.val false) : ℝ) ≤ (G.graph.maxCut : ℝ) := by
    exact_mod_cast (ClosureMaxCut.maxCut_spec G.graph).2 _
  exact hdec w _ hc1 hc2

/-- **Reader A's `reading_maxcut_main`**, from the frozen `main`, `BridgeA_cookLevin` and the machines. -/
theorem closure_A_maxcut_main (hmain : OptimalMaxCut.MainStatement) (hCL : ClosureMaxCut.BridgeA_cookLevin)
    (conv : ConvA) (norm : NormA) (chk : ∀ a b : ℕ, 0 < b → MaxCutB.Chk a b) :
    type_of% @ReaderA.reading_maxcut_main := by
  rintro α h1 h2 ⟨A, hA, happ⟩
  obtain ⟨R⟩ := hmain α h1 h2
  exact hCL (inP_of_approx R conv norm chk A hA happ)

end MaxCutA

#print axioms MaxCutA.inP_of_approx
#print axioms MaxCutA.closure_A_maxcut_main
