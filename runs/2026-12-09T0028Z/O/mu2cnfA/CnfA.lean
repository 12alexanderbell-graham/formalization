import Readings.ugames

/-!
# O155 reader A's `reading_minuncut_2cnf`: the 2CNF of a graph and `OPT_del ≤ OPT_uncut ≤ |D|` (run 2026-12-09T0028Z)

Reader A's version of run 2026-12-05T0228Z's `CnfC.lean` (reader C). Every edge `(u, v)` gives the clauses
`x_u ∨ x_v` and `¬x_u ∨ ¬x_v`; `cnfA` lists all positive clauses, then all negative ones. Under an assignment, an
edge violates exactly one of its clauses iff its ends are on the same side.

* `optDel_le`: `optDel (cnfA H) ≤ H.optUncut`;
* `optUncut_le_card`: every `D` with `SatAfterDeletion (cnfA H) D` has at least `H.optUncut` elements.

Reader A's `optDel` and `optUncut` are `Nat.find` (not `sInf`).
-/

open ReaderA

set_option linter.unusedSimpArgs false

namespace MU2A

def posA (e : ℕ × ℕ) : Clause2 := (⟨e.1, false⟩, ⟨e.2, false⟩)
def negA (e : ℕ × ℕ) : Clause2 := (⟨e.1, true⟩, ⟨e.2, true⟩)

/-- Reader A's 2CNF of a graph: positive clauses of every edge, then negative ones. -/
def cnfA (H : SGraph) : Formula2 := H.edges.map posA ++ H.edges.map negA

theorem cnfA_length (H : SGraph) : (cnfA H).length = 2 * H.edges.length := by
  simp [cnfA]; omega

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

/-- Clause `c` violated by `a`. -/
def viol (a : ℕ → Bool) (c : Clause2) : Bool := !(c.1.eval a) && !(c.2.eval a)

theorem sat_iff (a : ℕ → Bool) (c : Clause2) :
    (c.1.eval a = true ∨ c.2.eval a = true) ↔ viol a c = false := by
  cases h1 : c.1.eval a <;> cases h2 : c.2.eval a <;> simp [viol, h1, h2]

theorem count_viol (S : Finset ℕ) (E : List (ℕ × ℕ)) :
    (E.map posA ++ E.map negA).countP (viol (fun v => decide (v ∈ S))) =
      E.countP (fun e => decide (e.1 ∈ S) == decide (e.2 ∈ S)) := by
  rw [List.countP_append, List.countP_map, List.countP_map]
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.countP_cons]
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;>
      simp [Function.comp, viol, posA, negA, Lit.eval, h1, h2] at ih ⊢ <;> omega

/-- `OPT_del (cnfA H) ≤ OPT_uncut H`. -/
theorem optDel_le (H : SGraph) : optDel (cnfA H) ≤ H.optUncut := by
  classical
  obtain ⟨S, -, hS⟩ := Nat.find_spec (⟨H.edges.length, ∅, Finset.empty_subset _, List.countP_le_length⟩ :
    ∃ k, ∃ S : Finset ℕ, S ⊆ Finset.range H.n ∧ H.uncut S ≤ k)
  have hS' : H.uncut S ≤ H.optUncut := hS
  set a : ℕ → Bool := fun v => decide (v ∈ S)
  set F := cnfA H
  let D := (Finset.range F.length).filter (fun i => (F[i]?).any (viol a) = true)
  have hfeas : SatAfterDeletion F D := by
    refine ⟨a, fun i h hi => ?_⟩
    rw [sat_iff]
    by_contra hc
    refine hi (Finset.mem_filter.2 ⟨Finset.mem_range.2 h, ?_⟩)
    rw [any_get _ _ _ h]; simpa using hc
  have hcard : D.card = H.uncut S := by
    rw [card_filter_idx, SGraph.uncut]
    exact count_viol S H.edges
  have hsub : D ⊆ Finset.range F.length := Finset.filter_subset _ _
  unfold optDel
  exact Nat.find_min' _ ⟨D, hsub, hcard.le.trans hS', hfeas⟩

/-- Every feasible deletion set of `cnfA H` has at least `OPT_uncut H` elements. -/
theorem optUncut_le_card (H : SGraph) (D : Finset ℕ) (hD : SatAfterDeletion (cnfA H) D) :
    H.optUncut ≤ D.card := by
  classical
  obtain ⟨a, ha⟩ := hD
  set S := (Finset.range H.n).filter (fun v => a v = true)
  have hle : H.optUncut ≤ H.uncut S := by
    unfold SGraph.optUncut
    exact Nat.find_min' _ ⟨S, Finset.filter_subset _ _, le_rfl⟩
  refine hle.trans ?_
  set E := H.edges with hEdef
  have hmem : ∀ e ∈ E, ((e.1 ∈ S) ↔ a e.1 = true) ∧ ((e.2 ∈ S) ↔ a e.2 = true) := by
    intro e he
    have := H.valid e he
    simp [S, this.1, this.2.1]
  let q : ℕ × ℕ → Bool := fun e => decide (e.1 ∈ S) == decide (e.2 ∈ S)
  have hu : H.uncut S = ((Finset.range E.length).filter (fun j => (E[j]?).any q = true)).card := by
    rw [card_filter_idx]; rfl
  rw [hu]
  have hlen : (cnfA H).length = 2 * E.length := cnfA_length H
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
      have hi : E.length + j < (cnfA H).length := by omega
      have hnD : E.length + j ∉ D := by simpa [φ, h, hau] using hn
      have := (sat_iff a _).1 (ha (E.length + j) hi hnD)
      have hget : (cnfA H)[E.length + j] = negA E[j] := by
        simp [cnfA, List.getElem_append_right, hEdef]
      rw [hget] at this
      simp [viol, negA, Lit.eval, hau, hav] at this
    · have hau' : a E[j].1 = false := by simpa using hau
      have hav : a E[j].2 = false := by
        have h1 : E[j].1 ∉ S := fun h' => hau (hm1.1 h')
        have h2 : E[j].2 ∉ S := fun h' => h1 (hs'.2 h')
        simpa using fun h'' => h2 (hm2.2 h'')
      have hi : j < (cnfA H).length := by omega
      have hnD : j ∉ D := by simpa [φ, h, hau] using hn
      have := (sat_iff a _).1 (ha j hi hnD)
      have hget : (cnfA H)[j] = posA E[j] := by
        have h' : j < (H.edges.map posA).length := by simpa [hEdef] using h
        simp only [cnfA]
        rw [List.getElem_append_left h']
        simp [hEdef]
      rw [hget] at this
      simp [viol, posA, Lit.eval, hau', hav] at this
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range] at hi hj
    obtain ⟨hiE, -⟩ := hi
    obtain ⟨hjE, -⟩ := hj
    simp only [φ, hiE, hjE, dite_true] at hij
    split_ifs at hij <;> omega

end MU2A

#print axioms MU2A.optDel_le
#print axioms MU2A.optUncut_le_card
