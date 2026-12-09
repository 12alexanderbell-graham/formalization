import Closure.MaxCutCConv
import Closure.MaxCutBChk
import Closure.MaxCutBGlue
import Closure.VCHCList
import Closure.VCHAInd
import Closure.VCHAKeep
import Closure.TM2Dup
import Closure.UGamesBridgeCLCB

/-!
# O155 reader C's `reading_maxcut_main`: the glue (run 2026-12-09T0028Z)

As reader B's `MaxCutB.inP_of_approx` (run 2026-12-04T1428Z), with reader C's algorithm, which returns one side of the
cut as a vertex LIST (repeats allowed; the side is its `toFinset`), and as reader C's Min-UnCut approximation glue
`MUX.inP_of_approx` (run 2026-12-05T0228Z). On a binary-3SAT word `w`, with `G = R.construct w` (OpenAI's frozen gap
reduction) and `l = A (toCM G.graph)`:

  `G.bits ↦ enc G.bits ++ [ff,ff] ++ G.bits` (`TM2Dup.dup`)
  `↦ enc (ind l n) ++ [ff,ff] ++ G.bits` (`TM2Keep.keepT` of: `dup ; keepT (convComp ; A ; VCHC.convList) ;
     IndM.indComp`)
  `↦ decide (a · scale ≤ b · cutSize S)` (reader B's cut checker `MaxCutB.chk a b`), `S v = (v ∈ l)`,

with `β = a / b` the fixed rational threshold of `MaxCutB.decides_pos`. Reader C's guarantee holds on the well-formed
`toCM G.graph` (`MaxCutC.toCM_WF`); it gives `l`'s entries below `n`, and with `cross_toCM`, `maxCut_toCM` the
α-approximation of the frozen maximum cut; the threshold then decides binary 3SAT, and reader C's Cook–Levin
`UGamesBridgeCLCB.bridgeC_cookLevin` gives `P = NP`.
-/

open Turing OAI OAI.OptimalMaxCut

namespace MaxCutC

theorem indFrm_eq : ∀ l : List Bool, IndM.frm l = MaxCutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [IndM.frm, MaxCutGames.BinaryEncoding.frame, indFrm_eq l]

theorem frm_eq_encNat (n : ℕ) : IndM.frm n.bits = ReaderA.encNat n := by
  unfold ReaderA.encNat
  generalize n.bits = l
  induction l with
  | nil => rfl
  | cons b l ih => simp [IndM.frm, ih]

theorem Lw_eq (l : List ℕ) : IndM.Lw l = ReaderA.encList ReaderA.encNat l := by
  simp [IndM.Lw, ReaderA.encList, frm_eq_encNat]

theorem ind_eq (l : List ℕ) (n : ℕ) : IndM.ind l n = List.ofFn (fun v : Fin n => decide (v.val ∈ l.toFinset)) := by
  rw [List.ofFn_eq_map, IndM.ind, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  funext v
  simp

/-- The frozen output word after its vertex count. -/
def restM (G : ScaledGraph) : List Bool := MaxCutGames.BinaryEncoding.nameBits G.scale ++ tblM G.graph

theorem bits_eq (G : ScaledGraph) : G.bits = IndM.frm G.graph.vertices.bits ++ restM G := by
  simp [ScaledGraph.bits, restM, tblM, MaxCutGames.BinaryEncoding.nameBits, indFrm_eq]

theorem restM_big (G : ScaledGraph) : G.graph.vertices ≤ (restM G).length := by
  simp only [restM, List.length_append, tblM_length]
  have := Nat.le_mul_self G.graph.vertices
  omega

/-- **Binary 3SAT is in reader C's P, given reader C's α-approximation for Max-Cut on well-formed graphs and the
frozen gap reduction.** -/
theorem inP_of_approx {α : ℝ} (R : GapReduction α)
    (hA : ∃ A : ReaderC.VGraph → List ℕ, ReaderC.PolyTimeFinite ReaderC.encVGraph ReaderC.encList A ∧
      ∀ G : ReaderC.VGraph, G.WF → (∀ v ∈ A G, v < G.n) ∧
        α * (G.maxCut : ℝ) ≤ (G.cross (A G).toFinset : ℝ)) :
    ReaderC.InP {w | binary3SAT w} := by
  obtain ⟨A, ⟨hAc, hAfin⟩, hAq'⟩ := hA
  have hAq : ∀ G : ScaledGraph, (∀ v ∈ A (toCM G.graph), v < G.graph.vertices) ∧
      α * ((toCM G.graph).maxCut : ℝ) ≤ ((toCM G.graph).cross (A (toCM G.graph)).toFinset : ℝ) :=
    fun G => hAq' _ (toCM_WF G.graph)
  obtain ⟨β, hβ, hdec⟩ := MaxCutB.decides_pos R
  set a := β.num.toNat
  set b := β.den
  have hb : 0 < b := β.den_pos
  let chk := MaxCutB.chk a b hb
  -- the indicator of the algorithm's side, from the frozen output word
  let C1 := TM2Compose.Poly'.compPoly convComp hAc
  let AG := TM2Compose.Poly'.compPoly C1 VCHC.convList
  let Kp := TM2Keep.keepT AG
  let D : TM2ComputableInPolyTime ScaledGraph.bits (TM2Keep.encK ScaledGraph.bits) (fun G => (G, G.bits)) :=
    TM2Transducer.ofWord TM2Dup.dup (fun G => rfl)
  let DK := TM2Compose.Poly'.compPoly D Kp
  let inOf : ScaledGraph → IndM.In := fun G =>
    ⟨A (toCM G.graph), G.graph.vertices, restM G, fun x hx => (hAq G).1 x hx, restM_big G⟩
  let DKr : TM2ComputableInPolyTime ScaledGraph.bits IndM.In.enc inOf := MUC.retypeOut DK (by
    intro G
    simp [IndM.In.enc, inOf, Lw_eq, bits_eq])
  let I := TM2Compose.Poly'.compPoly DKr IndM.indComp
  -- keep the frozen word beside the indicator, then the cut checker
  let KI := TM2Keep.keepT I
  let D2 := TM2Compose.Poly'.compPoly D KI
  let P := TM2Compose.Poly'.compPoly D2 chk.comp
  let g : ScaledGraph → Bool := fun G =>
    chk.F (TM2Keep.enc (IndM.ind (A (toCM G.graph)) G.graph.vertices) ++ [false, false] ++ G.bits)
  let P' : TM2ComputableInPolyTime ScaledGraph.bits (fun b : Bool => [b]) g := MUC.retypeOut P (fun G => rfl)
  have fC1 : ∀ k, Finite (C1.tm.Γ k) := MUC.cfin _ _ convComp_fin hAfin
  have fAG : ∀ k, Finite (AG.tm.Γ k) := MUC.cfin _ _ fC1 VCHC.convList_fin
  have fKp : ∀ k, Finite (Kp.tm.Γ k) := TM2Keep.keepT_finite AG fAG
  have fD : ∀ k, Finite (D.tm.Γ k) := fun _ => by change Finite Bool; infer_instance
  have fDK : ∀ k, Finite (DK.tm.Γ k) := MUC.cfin _ _ fD fKp
  have fI : ∀ k, Finite (I.tm.Γ k) := MUC.cfin _ _ fDK IndM.indComp_fin
  have fKI : ∀ k, Finite (KI.tm.Γ k) := TM2Keep.keepT_finite I fI
  have fD2 : ∀ k, Finite (D2.tm.Γ k) := MUC.cfin _ _ fD fKI
  have fP : ∀ k, Finite (P.tm.Γ k) := MUC.cfin _ _ fD2 chk.fin
  refine ⟨g ∘ R.construct, fun w => ?_,
    ⟨TM2Compose.Poly'.compPoly R.computation P', MUC.cfin _ _ R.finiteAlphabet fP⟩⟩
  -- correctness
  set G := R.construct w with hG
  set l := A (toCM G.graph) with hl
  let S : Fin G.graph.vertices → Bool := fun v => decide (v.val ∈ l.toFinset)
  have hval : (g ∘ R.construct) w = decide (a * G.scale ≤ b * G.graph.cutSize S) := by
    show chk.F (TM2Keep.enc (IndM.ind l G.graph.vertices) ++ [false, false] ++ G.bits) = _
    rw [ind_eq]
    exact chk.spec G S
  rw [hval, decide_eq_true_iff, ← MaxCutB.rat_test hβ, Set.mem_ofPred_eq]
  have hc1 : α * (G.graph.maxCut : ℝ) ≤ (G.graph.cutSize S : ℝ) := by
    have := (hAq G).2
    rw [maxCut_toCM, cross_toCM] at this
    exact this
  have hc2 : (G.graph.cutSize S : ℝ) ≤ (G.graph.maxCut : ℝ) := by
    exact_mod_cast (ClosureMaxCut.maxCut_spec G.graph).2 S
  exact (hdec w _ hc1 hc2).symm

/-- **Reader C's `reading_maxcut_main`**, from the frozen Max-Cut theorem and Cook–Levin in reader C's model. -/
theorem closure_C_maxcut_main (hmain : OptimalMaxCut.MainStatement) : type_of% @ReaderC.reading_maxcut_main := by
  intro α h1 h2 hA
  rw [ClosureMaxCut.closure_C_GWconst] at h1
  obtain ⟨R⟩ := hmain α h1 h2
  exact UGamesBridgeCLCB.bridgeC_cookLevin (inP_of_approx R hA)

end MaxCutC

#print axioms MaxCutC.inP_of_approx
#print axioms MaxCutC.closure_C_maxcut_main
