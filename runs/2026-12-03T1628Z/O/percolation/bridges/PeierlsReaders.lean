import Closure.PercolationLattice
import Closure.PercolationPeierlsLattice

/-!
# Bridges `PeierlsA d`, `PeierlsB d`, `PeierlsC d` proved (target O, O145, auditor run 2026-12-03T1628Z)

For every `d ≥ 2` and each reader's own lattice, edge type, product law and critical parameter,
`p_c(ℤ^d) < 1`: at `p₀ = 1 - 1/(2·10⁸)` the reader's event "there is an infinite open cluster"
has positive probability (`PercPeierls.Lattice.lattice_survival` on the planar slice
`u ↦ u.1 e₀ + u.2 e₁`), so the reader's infimum is at most `p₀ < 1`.

With `LatticeStruct{A,B,C}` (run 2026-12-03T1228Z, `bridges/Lattice.lean`) this closes
Corollary `cor:lattices` of the quasi-transitive paper for readers A, B, C outright:
`closure_A_qt_cor_lattices_full`, `closure_B_lattices_full`,
`closure_B_lattice_hypotheses_full`, `closure_C_lattices_full`.
-/

set_option autoImplicit false

namespace PercClosure

open MeasureTheory ProbabilityTheory PercPeierls PercPeierls.Lattice PercPeierls.PlanarBoundary

section PeierlsBridges

variable {d : ℕ}

/-! ### Reader A -/

/-- Reader A's edge `{emb u, emb (u + e_k)}`. -/
def bondA (hd : 2 ≤ d) (u : Point) (k : Fin 2) : ↥((ReaderA.latticeGraph d).edgeSet) :=
  ⟨s(emb hd u, emb hd (u+unit k)), by
    rw [SimpleGraph.mem_edgeSet]
    change ∑ i, |emb hd u i - emb hd (u+unit k) i| = 1
    rw [emb_unit]
    exact single_abs_sum (dir hd k) (emb hd u)⟩

theorem peierlsA (d : ℕ) (hd : 2 ≤ d) : PeierlsA d := by
  classical
  have hpos : 0 < (ReaderA.latticeMG d).law p0 (ReaderA.latticeMG d).InfClusterEvent := by
    refine lattice_survival (bondA hd)
      (fun u v k l h => emb_pair_inj hd (congrArg Subtype.val h))
      (fun ω a b => (ReaderA.latticeMG d).OpenAdj ω (emb hd a) (emb hd b))
      (fun ω u k ho => ⟨⟨bondA hd u k, rfl, ho⟩, ⟨bondA hd u k, Sym2.eq_swap, ho⟩⟩)
      p0 p0_hp _ ?_
    intro ω hω
    refine ⟨0, ?_⟩
    refine (hω.image (emb_injective hd).injOn).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_setOf_eq] at hv
    have hc := rtg_map (q := (ReaderA.latticeMG d).OpenAdj ω) (emb hd) (fun a b h => h) hv
    rw [emb_zero] at hc
    exact hc
  unfold PeierlsA ReaderA.MultiGraph.pc ReaderA.crit
  simp only
  refine lt_of_le_of_lt (csInf_le ⟨0, fun _ ⟨h, _⟩ => h.1⟩ ⟨p0.2, hpos⟩) p0_lt_one

/-! ### Reader B -/

/-- Reader B's edge `{emb u, emb (u + e_k)}`. -/
def bondB (hd : 2 ≤ d) (u : Point) (k : Fin 2) : ↥((ReaderB.latticeGraph d).edgeSet) :=
  ⟨s(emb hd u, emb hd (u+unit k)), by
    rw [SimpleGraph.mem_edgeSet, ReaderB.latticeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨dir hd k, emb_unit hd u k⟩⟩
    have := emb_injective hd h
    fin_cases k <;> simp [unit, Prod.ext_iff] at this⟩

theorem bondConnB_of {ω : ReaderB.BondConfig (ReaderB.latticeGraph d)} {x y : Fin d → ℤ}
    (h : Relation.ReflTransGen
      (fun a b => ∃ e : ↥((ReaderB.latticeGraph d).edgeSet), e.1 = s(a, b) ∧ ω e = true) x y) :
    ReaderB.BondConn ω x y := by
  induction h with
  | refl => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | @tail b c _ hab ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨e, he, ho⟩ := hab
    have hadj : (ReaderB.latticeGraph d).Adj b c := by
      rw [← SimpleGraph.mem_edgeSet, ← he]; exact e.2
    refine ⟨w.concat hadj, fun f hf => ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hw f hf
    · rw [List.mem_singleton] at hf
      subst hf
      exact ⟨by rw [← he]; exact e.2, by rw [show (⟨_, _⟩ : ↥((ReaderB.latticeGraph d).edgeSet)) = e from Subtype.ext he.symm]; exact ho⟩

theorem peierlsB (d : ℕ) (hd : 2 ≤ d) : PeierlsB d := by
  classical
  have hpos : 0 < ReaderB.bondMeasure (ReaderB.latticeGraph d) p0
      (ReaderB.bondInfAny (ReaderB.latticeGraph d)) := by
    refine lattice_survival (bondB hd)
      (fun u v k l h => emb_pair_inj hd (congrArg Subtype.val h))
      (fun ω a b => ∃ e : ↥((ReaderB.latticeGraph d).edgeSet), e.1 = s(emb hd a, emb hd b) ∧ ω e = true)
      (fun ω u k ho => ⟨⟨bondB hd u k, rfl, ho⟩, ⟨bondB hd u k, Sym2.eq_swap, ho⟩⟩)
      p0 p0_hp _ ?_
    intro ω hω
    refine ⟨0, ?_⟩
    refine (hω.image (emb_injective hd).injOn).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_setOf_eq] at hv
    have hc := rtg_map
      (q := fun x y => ∃ e : ↥((ReaderB.latticeGraph d).edgeSet), e.1 = s(x, y) ∧ ω e = true)
      (emb hd) (fun a b h => h) hv
    rw [emb_zero] at hc
    exact bondConnB_of hc
  unfold PeierlsB ReaderB.pcBondAny
  refine lt_of_le_of_lt (sInf_le hpos) ?_
  exact p0_lt_one

/-! ### Reader C -/

/-- Reader C's edge `{emb u, emb (u + e_k)}`. -/
def bondC (hd : 2 ≤ d) (u : Point) (k : Fin 2) : ReaderC.NNEdge d :=
  ⟨s(emb hd u, emb hd (u+unit k)), emb hd u, emb hd (u+unit k), rfl, by
    change ∑ i, (emb hd u i - emb hd (u+unit k) i).natAbs = 1
    rw [emb_unit]
    exact single_natAbs_sum (dir hd k) (emb hd u)⟩

theorem peierlsC (d : ℕ) (hd : 2 ≤ d) : PeierlsC d := by
  classical
  have hpos : 0 < (ReaderC.latticeGraph d).bondMeas p0 {ω | (ReaderC.latticeGraph d).HasInfCluster ω} := by
    refine lattice_survival (bondC hd)
      (fun u v k l h => emb_pair_inj hd (congrArg Subtype.val h))
      (fun ω a b => ∃ e : ReaderC.NNEdge d, (ReaderC.latticeGraph d).ends e = s(emb hd a, emb hd b) ∧ ω e = true)
      (fun ω u k ho => ⟨⟨bondC hd u k, rfl, ho⟩, ⟨bondC hd u k, Sym2.eq_swap, ho⟩⟩)
      p0 p0_hp _ ?_
    intro ω hω
    refine ⟨0, ?_⟩
    refine (hω.image (emb_injective hd).injOn).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    simp only [Set.mem_setOf_eq] at hv
    have hc := rtg_map
      (q := fun x y => ∃ e : ReaderC.NNEdge d, (ReaderC.latticeGraph d).ends e = s(x, y) ∧ ω e = true)
      (emb hd) (fun a b h => h) hv
    rw [emb_zero] at hc
    exact hc
  unfold PeierlsC ReaderC.MGraph.pc
  exact lt_of_le_of_lt (csInf_le ⟨0, fun _ ⟨h, _⟩ => h.1⟩ ⟨p0.2, hpos⟩) p0_lt_one

/-! ### Corollary `cor:lattices`, closed outright -/

theorem closure_A_qt_cor_lattices_full : type_of% @ReaderA.reading_qt_cor_lattices :=
  closure_A_qt_cor_lattices_peierls peierlsA

theorem closure_B_lattices_full : type_of% @ReaderB.readingLattices :=
  closure_B_lattices_peierls peierlsB

theorem closure_B_lattice_hypotheses_full : type_of% @ReaderB.readingLatticeHypotheses :=
  closure_B_lattice_hypotheses_peierls peierlsB

theorem closure_C_lattices_full : type_of% @ReaderC.reading_lattices :=
  closure_C_lattices_peierls peierlsC

end PeierlsBridges

end PercClosure

#print axioms PercClosure.peierlsA
#print axioms PercClosure.peierlsB
#print axioms PercClosure.peierlsC
#print axioms PercClosure.closure_A_qt_cor_lattices_full
#print axioms PercClosure.closure_B_lattices_full
#print axioms PercClosure.closure_B_lattice_hypotheses_full
#print axioms PercClosure.closure_C_lattices_full
