import Readings.sidorenko
import ComparatorChallenges.SidorenkoCounterexample

/-! # Target O, family O67 (scope document 161): a counterexample to Sidorenko's conjecture. Closures of the
three blind readings' Theorem 1.1 against the frozen comparator statement `OAI.SidorenkoCounterexample.main`
(run 2026-12-02T0028Z).

The frozen statement asserts only the existence of a finite host `G` with an edge and `t(H,G) < p(G)^66`. The
readers' Theorem 1.1 also states that the pattern `H` built from the table has 35 vertices and 66 edges and is
bipartite (and reader A that every face is a triple). Those parts are facts about the table, proved here by
kernel evaluation: in particular the exponent `66` of the frozen statement is the edge count of the frozen `H`
(`frozen_edges`), so the frozen literal is the claim's `e(H)`. Each reader's table is proved equal to the
frozen one (`HA`, `HB`, `HC`), and each reader's densities equal the frozen ones on that `H`.
The two corollaries (amplification; injective supersaturation) and the forcing corollary have no frozen
statement: see `validation/EXTERNAL_O.md`, row O67. -/

namespace TargetO.Sidorenko


instance decAdj : DecidableRel OAI.SidorenkoCounterexample.H.Adj := fun a b => by
  cases a <;> cases b <;>
    simp only [OAI.SidorenkoCounterexample.H, OAI.SidorenkoCounterexample.incidence] <;> infer_instance

/-- The exponent 66 of the frozen statement is the number of edges of the frozen pattern. -/
theorem frozen_edges : Nat.card OAI.SidorenkoCounterexample.H.edgeSet = 66 := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide +kernel

theorem frozen_vertices : Nat.card OAI.SidorenkoCounterexample.PatternVertex = 35 := by simp

theorem frozen_bip : OAI.SidorenkoCounterexample.H.Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)) (by
    intro a b h
    cases a <;> cases b <;>
      simp_all [OAI.SidorenkoCounterexample.H, OAI.SidorenkoCounterexample.incidence])⟩

/-! ## Reader A -/

theorem tabA : ∀ i j, i ∈ ReaderA.face j ↔ i ∈ OAI.SidorenkoCounterexample.faces j := by decide

theorem HA : ReaderA.H = OAI.SidorenkoCounterexample.H := by
  ext a b
  cases a <;> cases b <;>
    simp [ReaderA.H, OAI.SidorenkoCounterexample.H, OAI.SidorenkoCounterexample.incidence, tabA]

theorem edgesA {V : Type} (G : SimpleGraph V) : ReaderA.edges G = G.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [ReaderA.edges, Set.mem_setOf_eq, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨u, v, h, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    · intro h; exact ⟨x, y, h, rfl⟩

theorem closure_A_caption : type_of% @ReaderA.reading_table_caption := by decide

theorem closure_A (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderA.reading_theorem_1_1 := by
  obtain ⟨n, hn, G, ⟨u, v, huv⟩, hlt⟩ := hF
  refine ⟨by decide, ⟨Set.range Sum.inl, ?_⟩, by simp, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> simp_all [ReaderA.H]
  · rw [ReaderA.numEdges, edgesA, HA]; exact frozen_edges
  · refine ⟨Fin n, inferInstance, G, ⟨⟨0, hn⟩⟩, ?_, ?_⟩
    · rw [ReaderA.numEdges, edgesA]
      haveI : Nonempty G.edgeSet := ⟨⟨s(u, v), huv⟩⟩
      exact Nat.one_le_iff_ne_zero.mpr (Nat.card_pos).ne'
    · have ht : ReaderA.tDens ReaderA.H G = OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.H G := by
        rw [HA]; rfl
      have hp : ReaderA.pDens G = OAI.SidorenkoCounterexample.edgeDensity G := by
        simp [ReaderA.pDens, OAI.SidorenkoCounterexample.edgeDensity, ReaderA.numEdges, edgesA]
      rw [ht, hp]; exact hlt

/-! ## Reader B -/

theorem tabB : ∀ j, ReaderB.faces j = OAI.SidorenkoCounterexample.faces j := by decide

theorem HB : ReaderB.H = OAI.SidorenkoCounterexample.H := by
  ext a b
  cases a <;> cases b <;>
    simp [ReaderB.H, OAI.SidorenkoCounterexample.H, OAI.SidorenkoCounterexample.incidence, tabB]

theorem homB {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) :
    ReaderB.hom A B = OAI.SidorenkoCounterexample.homCount A B :=
  Nat.card_congr
    { toFun := fun f => ⟨f, fun _ _ h => f.map_rel h⟩
      invFun := fun f => ⟨f.1, fun {a b} h => f.2 a b h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem closure_B (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderB.readingSidorenko := by
  obtain ⟨n, hn, G, ⟨u, v, huv⟩, hlt⟩ := hF
  refine ⟨by simp, by rw [HB]; exact frozen_edges, by rw [HB]; exact frozen_bip,
    n, G, hn, ⟨s(u, v), huv⟩, ?_⟩
  have ht : ReaderB.tDens ReaderB.H G = OAI.SidorenkoCounterexample.homDensity OAI.SidorenkoCounterexample.H G := by
    rw [HB]
    simp [ReaderB.tDens, OAI.SidorenkoCounterexample.homDensity, homB, Nat.card_eq_fintype_card]
  have hp : ReaderB.pDens G = OAI.SidorenkoCounterexample.edgeDensity G := by
    simp [ReaderB.pDens, OAI.SidorenkoCounterexample.edgeDensity, Nat.card_eq_fintype_card]
  rw [ht, hp]; exact hlt

/-! ## Reader C -/

theorem tabC : ∀ i j, ReaderC.inc i j ↔ i ∈ OAI.SidorenkoCounterexample.faces j := by
  unfold ReaderC.inc; decide

theorem HC : ReaderC.incH = OAI.SidorenkoCounterexample.H := by
  ext a b
  cases a <;> cases b <;>
    simp [ReaderC.incH, OAI.SidorenkoCounterexample.H, OAI.SidorenkoCounterexample.incidence, tabC]

theorem closure_C (hF : type_of% @OAI.SidorenkoCounterexample.main) :
    type_of% @ReaderC.reading_thm_1_1 := by
  obtain ⟨n, hn, G, ⟨u, v, huv⟩, hlt⟩ := hF
  refine ⟨by simp, by rw [HC]; exact frozen_edges, by rw [HC]; exact frozen_bip,
    Fin n, inferInstance, G, ⟨⟨0, hn⟩⟩, ?_, ?_⟩
  · haveI : Nonempty G.edgeSet := ⟨⟨s(u, v), huv⟩⟩
    exact Nat.card_pos
  · rw [HC]; exact hlt

end TargetO.Sidorenko

#print axioms TargetO.Sidorenko.closure_A
#print axioms TargetO.Sidorenko.closure_A_caption
#print axioms TargetO.Sidorenko.closure_B
#print axioms TargetO.Sidorenko.closure_C
