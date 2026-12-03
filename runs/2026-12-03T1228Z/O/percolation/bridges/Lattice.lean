import Closure.PercolationQT

/-!
# Bridge `LatticeStructX d` (readers A, B, C) for the `percolation` closure

For every `d` (in particular every `d ≥ 2`), the nearest-neighbour graph on `ℤ^d` of each reader is
connected (coordinate steps), locally finite (neighbours lie in the box `[x - 1, x + 1]`) and
quasi-transitive (translations are automorphisms, one orbit). The lattice readings are then closed
conditional only on the Peierls bridges `PeierlsX d`.
-/

namespace PercClosure

open MeasureTheory

section LatticeBridge

variable {d : ℕ}

/-- Connectivity by coordinate steps, for any symmetric relation containing the unit steps. -/
theorem rtg_of_steps (R : (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (hR : ∀ x i, R x (x + Pi.single i 1)) (hS : ∀ x y, R x y → R y x) (x y : Fin d → ℤ) :
    Relation.ReflTransGen R x y := by
  have line : ∀ (x : Fin d → ℤ) (i : Fin d) (n : ℤ),
      Relation.ReflTransGen R x (x + Pi.single i n) := by
    intro x i n
    refine Int.induction_on n ?_ ?_ ?_
    · simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen R x x)
    · intro k ih
      refine ih.tail ?_
      have := hR (x + Pi.single i (k : ℤ)) i
      rwa [add_assoc, ← Pi.single_add] at this
    · intro k ih
      refine ih.tail (hS _ _ ?_)
      have := hR (x + Pi.single i (-(k : ℤ) - 1)) i
      rwa [add_assoc, ← Pi.single_add, sub_add_cancel] at this
  suffices h : ∀ s : Finset (Fin d), ∀ x y : Fin d → ℤ, (∀ i, i ∉ s → x i = y i) →
      Relation.ReflTransGen R x y from h Finset.univ x y (fun i hi => absurd (Finset.mem_univ i) hi)
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro x y h
    have : x = y := funext fun i => h i (by simp)
    rw [this]
  · intro a s _ ih x y h
    refine (line x a (y a - x a)).trans (ih _ _ ?_)
    intro i hi
    by_cases hia : i = a
    · subst hia; simp
    · have := h i (by simp [hia, hi])
      simp [Pi.single_apply, hia, this]

theorem box_finite (v : Fin d → ℤ) : {w : Fin d → ℤ | ∀ i, |v i - w i| ≤ 1}.Finite := by
  refine (Set.finite_Icc (v - 1) (v + 1)).subset ?_
  intro w hw
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.1 (hw i)); simp only [Pi.sub_apply, Pi.one_apply]; linarith
  · have := (abs_le.1 (hw i)); simp only [Pi.add_apply, Pi.one_apply]; linarith

theorem sym2_finite {V : Type*} (P : Sym2 V → Prop) (v : V) (F : Set V) (hF : F.Finite)
    (h : ∀ w, P s(v, w) → w ∈ F) : {e : Sym2 V | v ∈ e ∧ P e}.Finite := by
  refine (hF.image (fun w => s(v, w))).subset ?_
  rintro e ⟨hv, hp⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact ⟨w, h w hp, rfl⟩

theorem step_bound (x : Fin d → ℤ) (i j : Fin d) :
    |x j - (x + Pi.single i (1 : ℤ) : Fin d → ℤ) j| ≤ 1 := by
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem step_sum (x : Fin d → ℤ) (i : Fin d) :
    ∑ j, |x j - (x + Pi.single i (1 : ℤ) : Fin d → ℤ) j| = 1 := by
  have : ∀ j, |x j - (x + Pi.single i (1 : ℤ) : Fin d → ℤ) j| = if j = i then 1 else 0 := by
    intro j; by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem step_natAbs_sum (x : Fin d → ℤ) (i : Fin d) :
    ∑ j, (x j - (x + Pi.single i (1 : ℤ) : Fin d → ℤ) j).natAbs = 1 := by
  have : ∀ j, (x j - (x + Pi.single i (1 : ℤ) : Fin d → ℤ) j).natAbs = if j = i then 1 else 0 := by
    intro j; by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Reader A -/

theorem A_adj_iff (x y : Fin d → ℤ) : (ReaderA.latticeGraph d).Adj x y ↔ ∑ i, |x i - y i| = 1 :=
  Iff.rfl

def transA (v : Fin d → ℤ) : ReaderA.latticeGraph d ≃g ReaderA.latticeGraph d where
  toEquiv := Equiv.addRight v
  map_rel_iff' := fun {a b} => by
    rw [A_adj_iff, A_adj_iff]
    simp only [Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]

theorem latticeStructA (d : ℕ) : LatticeStructA d := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    refine rtg_of_steps _ (fun x i => ?_) (fun x y h => ?_) x y
    · exact ⟨⟨s(x, x + Pi.single i 1), (A_adj_iff _ _).2 (step_sum x i)⟩, rfl⟩
    · obtain ⟨e, he⟩ := h
      exact ⟨e, he.trans Sym2.eq_swap⟩
  · intro v
    have hfin := sym2_finite (fun e => e ∈ (ReaderA.latticeGraph d).edgeSet) v _ (box_finite v)
      (fun w hw => by
        intro i
        have hw' : ∑ j, |v j - w j| = 1 := hw
        rw [← hw']
        exact Finset.single_le_sum (f := fun j => |v j - w j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i))
    refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
    intro e he
    exact ⟨he, e.2⟩
  · refine ⟨{0}, fun v => ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
    refine ⟨⟨(transA v).toEquiv, (transA v).mapEdgeSet, fun e => rfl⟩, ?_⟩
    simp [transA]

/-! ### Reader B -/

theorem B_shift (a b v s : Fin d → ℤ) : b + v = a + v + s ↔ b = a + s := by
  rw [add_right_comm a v s, add_left_inj]

def transB (v : Fin d → ℤ) : ReaderB.latticeGraph d ≃g ReaderB.latticeGraph d where
  toEquiv := Equiv.addRight v
  map_rel_iff' := fun {a b} => by
    show (ReaderB.latticeGraph d).Adj (a + v) (b + v) ↔ (ReaderB.latticeGraph d).Adj a b
    simp only [ReaderB.latticeGraph, SimpleGraph.fromRel_adj, ne_eq, add_left_inj, B_shift]

theorem latticeStructB (d : ℕ) : LatticeStructB d := by
  refine ⟨?_, ?_, ?_⟩
  · haveI : Nonempty (Fin d → ℤ) := ⟨0⟩
    refine ⟨fun x y => ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine rtg_of_steps _ (fun x i => ?_) (fun x y h => h.symm) x y
    simp only [ReaderB.latticeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ⟨i, rfl⟩⟩
    have := congrFun h i
    simp at this
  · intro v
    refine (box_finite v).subset ?_
    intro w hw j
    have hw' : (ReaderB.latticeGraph d).Adj v w := hw
    simp only [ReaderB.latticeGraph, SimpleGraph.fromRel_adj] at hw'
    rcases hw'.2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact step_bound v i j
    · rw [abs_sub_comm]; exact step_bound w i j
  · refine (Set.finite_singleton (Set.univ : Set (Fin d → ℤ))).subset ?_
    rintro _ ⟨x, rfl⟩
    refine Set.eq_univ_of_forall (fun y => ⟨transB (y - x), ?_⟩)
    simp [transB]

/-! ### Reader C -/

theorem C_nn_shift (x y v : Fin d → ℤ) : ReaderC.NN (x + v) (y + v) ↔ ReaderC.NN x y := by
  unfold ReaderC.NN
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

def edgeMapC (v : Fin d → ℤ) (e : ReaderC.NNEdge d) : ReaderC.NNEdge d :=
  ⟨Sym2.map (· + v) e.1, by
    obtain ⟨x, y, hxy, h⟩ := e.2
    exact ⟨x + v, y + v, by rw [hxy]; rfl, (C_nn_shift x y v).2 h⟩⟩

theorem edgeMapC_val (v : Fin d → ℤ) (e : ReaderC.NNEdge d) :
    (edgeMapC v e).1 = Sym2.map (· + v) e.1 := rfl

theorem edgeMapC_cancel (v : Fin d → ℤ) (e : ReaderC.NNEdge d) :
    edgeMapC (-v) (edgeMapC v e) = e := by
  apply Subtype.ext
  rw [edgeMapC_val, edgeMapC_val, Sym2.map_map]
  have : ((· + -v) ∘ (· + v) : (Fin d → ℤ) → (Fin d → ℤ)) = id :=
    funext fun x => by simp
  rw [this, Sym2.map_id]
  rfl

def tauC (v : Fin d → ℤ) : ReaderC.NNEdge d ≃ ReaderC.NNEdge d where
  toFun := edgeMapC v
  invFun := edgeMapC (-v)
  left_inv := fun e => edgeMapC_cancel v e
  right_inv := fun e => by
    have := edgeMapC_cancel (-v) e
    rwa [neg_neg] at this

theorem latticeStructC (d : ℕ) : LatticeStructC d := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    refine rtg_of_steps _ (fun x i => ?_) (fun x y h => ?_) x y
    · exact ⟨⟨s(x, x + Pi.single i 1), x, x + Pi.single i 1, rfl, step_natAbs_sum x i⟩, rfl⟩
    · obtain ⟨e, he⟩ := h
      exact ⟨e, he.trans Sym2.eq_swap⟩
  · intro v
    have hfin := sym2_finite (fun e => ∃ x y, e = s(x, y) ∧ ReaderC.NN x y) v _ (box_finite v)
      (fun w hw => by
        intro i
        obtain ⟨x, y, hxy, h⟩ := hw
        have key : ∀ a b : Fin d → ℤ, ReaderC.NN a b → |a i - b i| ≤ 1 := by
          intro a b hab
          have h1 : (a i - b i).natAbs ≤ 1 := by
            rw [← hab]
            exact Finset.single_le_sum (f := fun j => (a j - b j).natAbs) (fun j _ => Nat.zero_le _)
              (Finset.mem_univ i)
          rw [Int.abs_eq_natAbs]
          exact_mod_cast h1
        rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key _ _ h
        · rw [abs_sub_comm]; exact key _ _ h)
    refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
    intro e he
    exact ⟨he, e.2⟩
  · refine ⟨{0}, fun v => ⟨0, Finset.mem_singleton_self 0, Equiv.addRight v, ⟨tauC v, fun e => rfl⟩, ?_⟩⟩
    simp

/-! ### Lattice readings, conditional only on Peierls -/

theorem closure_A_qt_cor_lattices_peierls (hP : ∀ d, 2 ≤ d → PeierlsA d) :
    type_of% @ReaderA.reading_qt_cor_lattices :=
  closure_A_qt_cor_lattices (fun d _ => latticeStructA d) hP

theorem closure_B_lattices_peierls (hP : ∀ d, 2 ≤ d → PeierlsB d) :
    type_of% @ReaderB.readingLattices :=
  closure_B_lattices (fun d _ => latticeStructB d) hP

theorem closure_B_lattice_hypotheses_peierls (hP : ∀ d, 2 ≤ d → PeierlsB d) :
    type_of% @ReaderB.readingLatticeHypotheses :=
  closure_B_lattice_hypotheses (fun d _ => latticeStructB d) hP

theorem closure_C_lattices_peierls (hP : ∀ d, 2 ≤ d → PeierlsC d) :
    type_of% @ReaderC.reading_lattices :=
  closure_C_lattices (fun d _ => latticeStructC d) hP

end LatticeBridge

end PercClosure

#print axioms PercClosure.latticeStructA
#print axioms PercClosure.latticeStructB
#print axioms PercClosure.latticeStructC
#print axioms PercClosure.closure_A_qt_cor_lattices_peierls
#print axioms PercClosure.closure_B_lattices_peierls
#print axioms PercClosure.closure_B_lattice_hypotheses_peierls
#print axioms PercClosure.closure_C_lattices_peierls
