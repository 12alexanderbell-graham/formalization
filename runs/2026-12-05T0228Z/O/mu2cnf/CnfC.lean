import Closure.MUCGlue

/-!
# O155 reader C's `reading_minuncut_2cnf`: the 2CNF of a graph and `OPT_del = OPT_uncut` (run 2026-12-05T0228Z)

Every edge `(u, v)` gives the clauses `x_u ∨ x_v` and `¬x_u ∨ ¬x_v`; reader C's `cnfC` lists all positive clauses,
then all negative ones. Under an assignment, an edge violates exactly one of its clauses iff its ends are on the
same side. `OPTdel_le`: `OPT_del (cnfC H) ≤ OPT_uncut H`; `optUncut_le_card`: every feasible deletion set has at
least `OPT_uncut H` elements (edges with ends in range).
-/

open ReaderC

namespace MU2C

def posC (e : ℕ × ℕ) : PLit × PLit := (⟨e.1, false⟩, ⟨e.2, false⟩)
def negC (e : ℕ × ℕ) : PLit × PLit := (⟨e.1, true⟩, ⟨e.2, true⟩)

/-- Reader C's 2CNF of a graph: positive clauses of every edge, then negative ones. -/
def cnfC (H : VGraph) : TwoCNF := H.edges.map posC ++ H.edges.map negC

theorem cnfC_length (H : VGraph) : (cnfC H).length = 2 * H.edges.length := by
  simp [cnfC]; omega

/-- Index filters count like `countP`. -/
theorem card_filter_idx {α : Type} (q : α → Bool) :
    ∀ F : List α, ((Finset.range F.length).filter (fun i => (F[i]?).any q = true)).card = F.countP q
  | [] => by simp
  | x :: F => by
    have ih := card_filter_idx q F
    rw [List.length_cons, Finset.range_add_one', Finset.filter_insert, Finset.filter_map]
    by_cases hx : q x = true
    · rw [if_pos (by simpa using hx), Finset.card_insert_of_notMem (by simp), Finset.card_map,
        List.countP_cons_of_pos hx, ← ih]
      congr 2
    · rw [if_neg (by simpa using hx), Finset.card_map, List.countP_cons_of_neg hx, ← ih]
      congr 1

theorem any_get {α : Type} (q : α → Bool) (F : List α) (i : ℕ) (h : i < F.length) :
    (F[i]?).any q = q F[i] := by
  rw [List.getElem?_eq_getElem h]; rfl

theorem litTrue_f (a : ℕ → Bool) (v : ℕ) : litTrue a ⟨v, false⟩ ↔ a v = true := by
  simp [litTrue]

theorem litTrue_t (a : ℕ → Bool) (v : ℕ) : litTrue a ⟨v, true⟩ ↔ a v = false := by
  cases h : a v <;> simp [litTrue, h]

/-- Clause `c` violated by `a`. -/
def viol (a : ℕ → Bool) (c : PLit × PLit) : Bool := !(a c.1.var != c.1.neg) && !(a c.2.var != c.2.neg)

theorem twoTrue_iff (a : ℕ → Bool) (c : PLit × PLit) : twoTrue a c ↔ viol a c = false := by
  rcases c with ⟨⟨u, s⟩, ⟨v, t⟩⟩
  cases s <;> cases t <;> cases hu : a u <;> cases hv : a v <;> simp [twoTrue, litTrue, viol, hu, hv]

theorem count_viol (S : Finset ℕ) (E : List (ℕ × ℕ)) :
    (E.map posC ++ E.map negC).countP (viol (fun v => decide (v ∈ S))) =
      E.countP (fun e => decide ((e.1 ∈ S) = (e.2 ∈ S))) := by
  rw [List.countP_append, List.countP_map, List.countP_map]
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.countP_cons]
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;>
      simp [Function.comp, viol, posC, negC, h1, h2] at ih ⊢ <;> omega

/-- `OPT_del (cnfC H) ≤ OPT_uncut H`. -/
theorem OPTdel_le (H : VGraph) : OPTdel (cnfC H) ≤ H.optUncut := by
  classical
  have hne : {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range H.n ∧ c = H.uncut S}.Nonempty :=
    ⟨_, ∅, Finset.empty_subset _, rfl⟩
  obtain ⟨S, -, hS⟩ := Nat.sInf_mem hne
  rw [VGraph.optUncut, hS]
  set a : ℕ → Bool := fun v => decide (v ∈ S)
  set F := cnfC H
  let D := (Finset.range F.length).filter (fun i => (F[i]?).any (viol a) = true)
  have hfeas : delFeasible F D := by
    refine ⟨a, fun i h hi => ?_⟩
    rw [twoTrue_iff]
    by_contra hc
    refine hi (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, ?_⟩)
    rw [any_get _ _ _ h]; simpa using hc
  have hcard : D.card = H.uncut S := by
    rw [card_filter_idx, VGraph.uncut, ← List.countP_eq_length_filter]
    exact count_viol S H.edges
  have hsub : D ⊆ Finset.range F.length := Finset.filter_subset _ _
  unfold OPTdel
  exact (Nat.sInf_le (show D.card ∈ {c : ℕ | ∃ D : Finset ℕ, D ⊆ Finset.range F.length ∧
    delFeasible F D ∧ c = D.card} from ⟨D, hsub, hfeas, rfl⟩)).trans hcard.le

/-- Every feasible deletion set of `cnfC H` has at least `OPT_uncut H` elements (edges with ends in range). -/
theorem optUncut_le_card (H : VGraph) (hH : ∀ e ∈ H.edges, e.1 < H.n ∧ e.2 < H.n)
    (D : Finset ℕ) (hD : delFeasible (cnfC H) D) : H.optUncut ≤ D.card := by
  classical
  obtain ⟨a, ha⟩ := hD
  set S := (Finset.range H.n).filter (fun v => a v = true)
  have hle : H.optUncut ≤ H.uncut S := Nat.sInf_le ⟨S, Finset.filter_subset _ _, rfl⟩
  refine hle.trans ?_
  set E := H.edges with hEdef
  have hmem : ∀ e ∈ E, ((e.1 ∈ S) ↔ a e.1 = true) ∧ ((e.2 ∈ S) ↔ a e.2 = true) := by
    intro e he
    have := hH e he
    simp [S, this.1, this.2]
  let q : ℕ × ℕ → Bool := fun e => decide ((e.1 ∈ S) = (e.2 ∈ S))
  have hu : H.uncut S = ((Finset.range E.length).filter (fun j => (E[j]?).any q = true)).card := by
    rw [card_filter_idx, VGraph.uncut, List.countP_eq_length_filter]
  rw [hu]
  have hlen : (cnfC H).length = 2 * E.length := cnfC_length H
  let φ : ℕ → ℕ := fun j => if h : j < E.length then (if a E[j].1 then E.length + j else j) else j
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range] at hj
    obtain ⟨h, hs⟩ := hj
    rw [any_get _ _ _ h] at hs
    have hs' : (E[j].1 ∈ S ↔ E[j].2 ∈ S) := by simpa [q] using hs
    obtain ⟨hm1, hm2⟩ := hmem _ (List.getElem_mem h)
    simp only [Finset.mem_coe]
    by_contra hn
    by_cases hau : a E[j].1 = true
    · have hav : a E[j].2 = true := hm2.1 (hs'.1 (hm1.2 hau))
      have hi : E.length + j < (cnfC H).length := by omega
      have hnD : E.length + j ∉ D := by simpa [φ, h, hau] using hn
      have := (twoTrue_iff a _).1 (ha (E.length + j) hi hnD)
      have hget : (cnfC H).get ⟨E.length + j, hi⟩ = negC E[j] := by
        simp [cnfC, List.getElem_append_right, hEdef]
      rw [hget] at this
      simp [viol, negC, hau, hav] at this
    · have hau' : a E[j].1 = false := by simpa using hau
      have hav : a E[j].2 = false := by
        have h1 : E[j].1 ∉ S := fun h' => hau (hm1.1 h')
        have h2 : E[j].2 ∉ S := fun h' => h1 (hs'.2 h')
        simpa using fun h'' => h2 (hm2.2 h'')
      have hi : j < (cnfC H).length := by omega
      have hnD : j ∉ D := by simpa [φ, h, hau] using hn
      have := (twoTrue_iff a _).1 (ha j hi hnD)
      have hget : (cnfC H).get ⟨j, hi⟩ = posC E[j] := by
        have h' : j < (H.edges.map posC).length := by simpa [hEdef] using h
        simp only [cnfC, List.get_eq_getElem]
        rw [List.getElem_append_left h']
        simp [hEdef]
      rw [hget] at this
      simp [viol, posC, hau', hav] at this
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range] at hi hj
    obtain ⟨hiE, -⟩ := hi
    obtain ⟨hjE, -⟩ := hj
    simp only [φ, hiE, hjE, dite_true] at hij
    split_ifs at hij <;> omega

end MU2C

#print axioms MU2C.OPTdel_le
#print axioms MU2C.optUncut_le_card
