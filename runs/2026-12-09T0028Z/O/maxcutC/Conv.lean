import Closure.MUXDrop
import Closure.MaxCutOpt

/-!
# O155 reader C's `reading_maxcut_main`: the graph converter (run 2026-12-09T0028Z)

A polynomial-time machine from OpenAI's frozen Max-Cut output word `G.bits` (`frame n.bits ++ frame scale.bits ++`
the `n × n` adjacency table) to reader C's `encVGraph (toCM G.graph)`, the same graph as an edge list (edges `u < v`,
row by row), with the same cuts (`cross_toCM`) and the same maximum cut (`maxCut_toCM`); `toCM` is well formed
(`toCM_WF`).

Machine (every stage composed with `TM2Compose.Poly'.compPoly`):

  `G.bits ↦ frame n.bits ++ tbl ++ frame []` (one finite-state transducer `δs`: copy the first frame, drop the
     scale's frame, copy the table, append the empty frame; this is `MUC.ORaw.enc` of the word with threshold `0`)
  `↦ tk n ++ tk E ++ edges ++ lits thr` (run 2026-12-05T0228Z's `MUC.convComp`)
  `↦ tk n ++ tk E ++ edges` (`MUX.δd`, drops the literal pairs)
  `↦ encVGraph (toCM G.graph)` (reader C's counting machine `UGC.ubCComp`).
-/

open Turing OAI OAI.OptimalMaxCut UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutC

/-! ## The front transducer -/

/-- `a0 a1`: inside the vertex-count frame (copied); `b0 b1`: inside the scale frame (dropped); `c`: the table. -/
inductive TQ | a0 | a1 | b0 | b1 | c
  deriving DecidableEq

instance : Fintype TQ :=
  ⟨{.a0, .a1, .b0, .b1, .c}, by intro x; cases x <;> simp⟩

def δs : TQ → Bool → TQ × List Bool
  | .a0, true => (.a1, [true])
  | .a0, false => (.b0, [false])
  | .a1, b => (.a0, [b])
  | .b0, true => (.b1, [])
  | .b0, false => (.c, [])
  | .b1, _ => (.b0, [])
  | .c, b => (.c, [b])

/-- At the end of the table: the empty frame (threshold `0`). -/
def fs : TQ → List Bool
  | .c => [false]
  | _ => []

theorem run_c : ∀ w : List Bool, StackMachines.runT δs fs .c w = w ++ [false]
  | [] => rfl
  | b :: w => by simp [StackMachines.runT, δs, run_c w]

theorem run_b : ∀ (l w : List Bool), StackMachines.runT δs fs .b0 (frm l ++ w) = StackMachines.runT δs fs .c w
  | [], w => by simp [frm, StackMachines.runT, δs]
  | b :: l, w => by simp [frm, StackMachines.runT, δs, run_b l w]

theorem run_a : ∀ (l w : List Bool),
    StackMachines.runT δs fs .a0 (frm l ++ w) = frm l ++ StackMachines.runT δs fs .b0 w
  | [], w => by simp [frm, StackMachines.runT, δs]
  | b :: l, w => by simp [frm, StackMachines.runT, δs, run_a l w]

theorem frm_eq : ∀ l : List Bool, frm l = MaxCutGames.BinaryEncoding.frame l
  | [] => rfl
  | b :: l => by simp [frm, MaxCutGames.BinaryEncoding.frame, frm_eq l]

/-! ## The graph -/

/-- The frozen adjacency table, row by row. -/
def tblM (G : Graph) : List Bool :=
  (List.finRange G.vertices).flatMap fun u => (List.finRange G.vertices).map fun v => G.adj u v

theorem tblM_length (G : Graph) : (tblM G).length = G.vertices * G.vertices := by
  simp [tblM, List.length_flatMap, List.sum_replicate]

/-- The frozen word with its scale replaced by the threshold `0`, as run 0228Z's typed converter input. -/
def oraw (G : ScaledGraph) : MUC.ORaw := ⟨G.graph.vertices, 0, tblM G.graph, tblM_length G.graph⟩

theorem enc_oraw (G : ScaledGraph) : StackMachines.runT δs fs .a0 G.bits = (oraw G).enc := by
  simp only [ScaledGraph.bits, MaxCutGames.BinaryEncoding.nameBits, ← frm_eq, List.append_assoc]
  rw [run_a, run_b, run_c]
  simp [MUC.ORaw.enc, oraw, tblM, frm]

/-- **The frozen graph as reader C's graph**: its edges `u < v`, row by row. -/
def toCM (G : Graph) : ReaderC.VGraph := ⟨G.vertices, edgesOf G.vertices (tblM G)⟩

theorem ub_bare (r : MUC.ORaw) :
    UGC.ubC 0 (TM2Transducer.run MUX.δd 0 r.out) = ReaderC.encVGraph ⟨r.n, edgesOf r.n r.tbl⟩ := by
  rw [MUX.drop_out]
  have hE : ∀ E : List (ℕ × ℕ), ∀ w, UGC.ubC 0 (E.flatMap MUC.pc ++ w) =
      E.flatMap (fun e => ReaderC.encNum e.1 ++ ReaderC.encNum e.2) ++ UGC.ubC 0 w := by
    intro E; induction E with
    | nil => intro w; simp
    | cons e E ih => intro w; simp [List.flatMap_cons, MUC.pc, UGC.ubC_tk, ih, List.append_assoc]
  have := hE (edgesOf r.n r.tbl) []
  simp only [List.append_nil, UGC.ubC_nil] at this
  simp only [List.append_assoc, UGC.ubC_tk, this]
  simp [ReaderC.encVGraph]

/-! ## The machine -/

noncomputable def tdc : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (StackMachines.runT δs fs .a0) :=
  StackMachines.transducer δs fs .a0 1
    (by intro q b; cases q <;> cases b <;> simp [δs])
    (by intro q; cases q <;> simp [fs])

/-- **The converter**: the frozen Max-Cut output word to reader C's code of the same graph. -/
noncomputable def convComp :
    TM2ComputableInPolyTime ScaledGraph.bits ReaderC.encVGraph (fun G => toCM G.graph) :=
  MUC.retypeOut
    (TM2Compose.Poly'.compPoly
      (TM2Compose.Poly'.compPoly
        (TM2Compose.Poly'.compPoly (TM2Transducer.ofWord tdc enc_oraw) MUC.convComp)
        (TM2Transducer.computable MUX.δd 0))
      UGC.ubCComp)
    (fun G => ub_bare (oraw G))

theorem convComp_fin : ∀ k, Finite (convComp.tm.Γ k) :=
  MUC.cfin _ _
    (MUC.cfin _ _ (MUC.cfin _ _ (fun _ => by change Finite Bool; infer_instance) MUC.convComp_fin)
      (fun _ => by change Finite Bool; infer_instance))
    UGC.ubCComp_fin

/-! ## Same graph: well formed, same cuts, same maximum cut -/

theorem toCM_WF (G : Graph) : (toCM G).WF := by
  refine ⟨fun e he => ?_, ?_⟩
  · have := MUC.mem_edgesOf he
    exact ⟨by simp only [toCM]; omega, this.2, by omega⟩
  · exact (MUC.edgesOf_nodup _ _).map (fun a b h => MUC.sym2_inj h)

theorem tblM_getD (G : Graph) (i j : Fin G.vertices) :
    (tblM G).getD (i.val * G.vertices + j.val) false = G.adj i j := by
  unfold tblM
  rw [MUC.getD_flatMap_uniform _ G.vertices (fun a => by simp) false _ i j (by simp) j.isLt]
  simp

/-- Reader C's cut count of a vertex set is the frozen cut size of its indicator. -/
theorem cross_toCM (G : Graph) (S : Finset ℕ) :
    (toCM G).cross S = G.cutSize (fun u => decide (u.val ∈ S)) := by
  unfold ReaderC.VGraph.cross toCM
  rw [← List.countP_eq_length_filter]
  simp only
  rw [MUC.countP_edgesOf G.vertices (tblM G) (fun a b => decide ((a ∈ S) ≠ (b ∈ S)))]
  unfold Graph.cutSize
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
  rw [tblM_getD]
  by_cases h1 : u < v <;> by_cases h2 : G.adj u v = true <;> by_cases h3 : (↑u ∈ S) <;>
    by_cases h4 : (↑v ∈ S) <;> simp [h1, h2, h3, h4, Fin.lt_def]

/-- Reader C's maximum cut of the translated graph is the frozen maximum cut. -/
theorem maxCut_toCM (G : Graph) : (toCM G).maxCut = G.maxCut := by
  obtain ⟨⟨cut, hcut⟩, hle⟩ := ClosureMaxCut.maxCut_spec G
  unfold ReaderC.VGraph.maxCut
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · let S : Finset ℕ := (Finset.univ.filter fun u : Fin G.vertices => cut u = true).map Fin.valEmbedding
    have hS : S ⊆ Finset.range (toCM G).n := by
      intro x hx
      simp only [S, Finset.mem_map, Fin.valEmbedding_apply] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Finset.mem_range.2 i.isLt
    have hcut' : (fun u : Fin G.vertices => decide (u.val ∈ S)) = cut := by
      funext u
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
      by_cases h : cut u = true
      · simp only [h, decide_eq_true_eq]; exact ⟨u, h, rfl⟩
      · simp only [Bool.not_eq_true] at h
        simp only [h, decide_eq_false_iff_not, not_exists, not_and]
        intro x hx hxu; rw [Fin.ext hxu] at hx; simp [h] at hx
    exact ⟨S, hS, by rw [cross_toCM, hcut', hcut]⟩
  · rintro c ⟨S, -, rfl⟩
    rw [cross_toCM]
    exact hle _

end MaxCutC

#print axioms MaxCutC.convComp
#print axioms MaxCutC.convComp_fin
#print axioms MaxCutC.toCM_WF
#print axioms MaxCutC.cross_toCM
#print axioms MaxCutC.maxCut_toCM
