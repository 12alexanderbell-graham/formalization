import Readings.matchings
import ComparatorChallenges.TriangleFace

/-!
# Closure (family matchings): triangle-expansion readings against `TriangleFace198.triangle_expansion_face`

Links:
* `ReaderA.reading_expansion_third`: closed outright (`closure_A_expansion_third`, the map keeps or copies
  coordinates; the frozen clause is the same triviality).
* `ReaderC.reading_expansion`: gap proved, the reading is false (`gap_C_expansion`). Reader C describes `G'`
  abstractly (vertex embedding `κ : V → W`, triangle `t`, edge maps `ι`, `f`) but never removes `v`: `κ v` may be
  a vertex of `G'` of degree zero (and `W` may contain further vertices). Counterexample: three parallel edges
  between the vertices `0` and `1` of `Fin 2`, `v = 0`, `W = Fin 2 ⊕ Fin 3`, `κ = inl`, `t = inr`; then `inl 0`
  is isolated in `G'`, `P(G')` is empty, so `Q_T` is empty while `P(G)` is not, and no map carries `P(G)` onto
  `Q_T`.
* `ReaderA.reading_expansion_face`, `ReaderA.reading_expansion_iso`, `ReaderA.reading_expansion_minFace`,
  `ReaderB.reading_expansion_face`: open, with these named bridges (not proved in the time box):
  - (T1, relabelling) the frozen statement is existential in the labelling `c` of the three edges at `v`,
    the readings are universal in it (reader A: every injective `e : Fin 3 → E`; reader B: `e3`, `idx`). Needed:
    the frozen conclusion is invariant under a permutation of `Fin 3` applied to `c` (the expansion is
    equivariant: `f_i` joins the two tips other than `t_i`).
  - (T2, graph isomorphism) reader A's and B's `G'` has vertices `{w // w ≠ v} ⊕ Fin 3`, the frozen
    `triangleExpansion` has `V ⊕ Fin 2` with `v` itself as tip `0`; both have edges `E ⊕ Fin 3`, with the
    same edge labels. Needed: polytope, cut mass of the three tips, faces and minimal faces are transported by
    the vertex bijection, which fixes edge coordinates.
  - (T3, face notion) readers A and B state `IsExposed` (B also defines the minimal face through exposed
    faces); the frozen statement gives `Convex ∧ IsExtreme` and minimal faces through convex extreme sets;
    reader A's `minFace` drops `Convex`. Needed: for a polytope (convex hull of a finite set in `ℝ^n`) a convex
    extreme subset is exposed, and the intersection of all extreme (resp. exposed, resp. convex extreme) subsets
    containing `x` coincide. Mathlib has `IsExposed.isExtreme` only in the other direction.
  For `Q_T` itself (T3) has a direct route: every perfect matching of `G'` meets `δ(T)` in an odd number of
  edges, so `y(δ(T)) ≥ 1` on `P(G')` and `Q_T` is the set of minimizers of a linear functional.
Findings on the frozen statement: its uniform-one-third clause holds for every `x` (not only `x ∈ P(G)`) and is
trivial; the face is asserted as `IsExtreme` (with `Convex`), not as an exposed face; the labelling `c` is chosen
by the prover (existential), which is harmless only through (T1).
-/

namespace ClosureMatchingsTF

theorem closure_A_expansion_third : type_of% @ReaderA.reading_expansion_third := by
  intro V E _ _ _ _ ends v e u _ x _ hall g'
  show x (Sum.elim id e g') = 1 / 3
  exact hall _

/-! ### Reader C: the counterexample -/

/-- Three parallel edges between `0` and `1`. -/
def G0 : ReaderC.MG (Fin 2) (Fin 3) where
  ends _ := s(0, 1)
  nondiag _ := by simp [Sym2.mk_isDiag_iff]

/-- The expansion with `v = 0` kept as an isolated vertex `inl 0`. -/
def G1 : ReaderC.MG (Fin 2 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) where
  ends := Sum.elim (fun i => s(Sum.inr i, Sum.inl 1)) (fun i => s(Sum.inr (i + 1), Sum.inr (i + 2)))
  nondiag g := by
    rcases g with i | i
    · simp [Sym2.mk_isDiag_iff]
    · simp only [Sum.elim_inr, Sym2.mk_isDiag_iff, Sum.inr.injEq]
      fin_cases i <;> decide

theorem G1_noPM : ReaderC.PolyP G1 = ∅ := by
  classical
  have h : {x | ∃ M ∈ ReaderC.PMs G1, x = ReaderC.indic M} = (∅ : Set (Fin 3 ⊕ Fin 3 → ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨M, hM, -⟩
    unfold ReaderC.PMs at hM
    rw [Finset.mem_filter] at hM
    obtain ⟨g, ⟨-, hg⟩, -⟩ := hM.2 (Sum.inl 0)
    rcases g with i | i
    · simp [G1] at hg
    · simp [G1] at hg
  unfold ReaderC.PolyP
  rw [h, convexHull_empty]

theorem G0_PM : ReaderC.indic {0} ∈ ReaderC.PolyP G0 := by
  classical
  apply subset_convexHull
  refine ⟨{0}, ?_, rfl⟩
  unfold ReaderC.PMs
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun w => ⟨0, ⟨Finset.mem_singleton_self 0, ?_⟩, ?_⟩⟩
  · fin_cases w <;> simp [G0]
  · rintro y ⟨hy, -⟩
    exact Finset.mem_singleton.1 hy

theorem gap_C_expansion : ¬ (type_of% @ReaderC.reading_expansion) := by
  intro h
  have := h G0 G1 0 (fun _ => 1) id Sum.inr Sum.inl Sum.inr Sum.inl Function.injective_id
    Sum.inl_injective Sum.inr_injective Sum.inr_injective Sum.inl_injective
    (fun _ => rfl) (fun g _ => ⟨g, rfl⟩)
    (fun g => by rcases g with g | g; exacts [Or.inl ⟨g, rfl⟩, Or.inr ⟨g, rfl⟩])
    (fun _ => rfl) (fun g hg => absurd rfl (hg g)) (fun _ => rfl)
  obtain ⟨-, L, -, -, -, himg, -⟩ := this
  have hmem : L (ReaderC.indic {0}) ∈ ⇑L '' ReaderC.PolyP G0 := ⟨_, G0_PM, rfl⟩
  rw [himg] at hmem
  have := hmem.1
  rw [G1_noPM] at this
  exact this

end ClosureMatchingsTF

#print axioms ClosureMatchingsTF.closure_A_expansion_third
#print axioms ClosureMatchingsTF.gap_C_expansion
