import Closure.MinUncut2CNFIface
import Closure.TM2Compose

/-!
# O155 reader B, `reading_minuncut_2cnf` from reader B's Min-UnCut main reading and a converter (the glue)

`optDel_cnfOf`: for every graph, `optDel (cnfOf G) = optUncut G`. Under an assignment `a`, the clauses
`x_i ∨ x_j`, `¬x_i ∨ ¬x_j` of an edge are both satisfied iff `a i ≠ a j`, and exactly one is violated otherwise; so the
set of violated clause occurrences is a feasible deletion of size `uncut (a ∘ val)`, and every feasible deletion
contains the violated occurrences of its own satisfying assignment.

`closure_B_minuncut_2cnf`: reader B's Min-UnCut reduction at `K = ⌈C⌉₊ + 1`, followed by the converter `Conv2`
(composed with `TM2Compose.Poly'.compPoly`), is reader B's gap reduction from 3SAT to Min-2CNF-Deletion.
-/

open ReaderB

namespace MinUncut2CNF

/-! ## Violated clauses -/

/-- `1` if the clause is violated by `a`, else `0`. -/
noncomputable def viol (a : ℕ → Bool) (c : Clause2) : ℕ := by
  classical
  exact if clause2Holds a c then 0 else 1

/-- The violated clause occurrences. -/
noncomputable def violSet (F : List Clause2) (a : ℕ → Bool) : Finset (Fin F.length) := by
  classical
  exact Finset.univ.filter fun i => ¬ clause2Holds a (F.get i)

theorem violSet_card (F : List Clause2) (a : ℕ → Bool) : (violSet F a).card = (F.map (viol a)).sum := by
  classical
  unfold violSet
  rw [Finset.card_filter, Fin.sum_univ_def]
  conv_rhs => rw [← List.map_get_finRange F, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, viol]
  by_cases h : clause2Holds a (F.get i) <;> simp [h]

theorem violSet_isDeletion (F : List Clause2) (a : ℕ → Bool) : IsDeletion F (violSet F a) := by
  classical
  refine ⟨a, fun i hi => ?_⟩
  simpa [violSet] using hi

theorem violSet_subset (F : List Clause2) (D : Finset (Fin F.length)) (a : ℕ → Bool)
    (h : ∀ i : Fin F.length, i ∉ D → clause2Holds a (F.get i)) : violSet F a ⊆ D := by
  classical
  intro i hi
  by_contra hD
  simp only [violSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi (h i hD)

theorem sum_flatMap' {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- The two clauses of an edge: one violation iff the ends have the same value. -/
theorem viol_edge (a : ℕ → Bool) (i j : ℕ) :
    ((edgeClauses i j).map (viol a)).sum = if a i = a j then 1 else 0 := by
  classical
  simp only [edgeClauses, viol, clause2Holds, litHolds, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  rcases Bool.eq_false_or_eq_true (a i) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (a j) with h2 | h2 <;> simp [h1, h2]

/-- Sums over `pairsLt` are double sums over `i < j`. -/
theorem sum_pairsLt (n : ℕ) (g : Fin n → Fin n → ℕ) :
    ((pairsLt n).map fun p => g p.1 p.2).sum = ∑ i, ∑ j, if i < j then g i j else 0 := by
  unfold pairsLt
  rw [List.map_flatMap, sum_flatMap', Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Fin.sum_univ_def, List.map_map]
  induction (List.finRange n) with
  | nil => simp
  | cons j l ih =>
    by_cases h : i < j
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

theorem violSet_card_cnfOf (G : Graph) (a : ℕ → Bool) :
    (violSet (cnfOf G) a).card = G.uncut (fun i => a i.val) := by
  classical
  rw [violSet_card, cnfOf, List.map_flatMap, sum_flatMap']
  simp only [viol_edge]
  have : ∀ l : List (Fin G.n × Fin G.n),
      ((l.filter fun p => G.adj p.1 p.2).map fun p => if a p.1.val = a p.2.val then 1 else 0).sum =
      (l.map fun p => if G.adj p.1 p.2 = true ∧ a p.1.val = a p.2.val then 1 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      by_cases h : G.adj p.1 p.2 = true
      · simp [List.filter_cons, h, ih]
      · simp [List.filter_cons, h, ih]
  rw [this, sum_pairsLt (g := fun i j => if G.adj i j = true ∧ a i.val = a j.val then 1 else 0)]
  unfold Graph.uncut
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> simp [h1]

/-- **`OPT_del (cnfOf G) = OPT_uncut G`.** -/
theorem optDel_cnfOf (G : Graph) : optDel (cnfOf G) = G.optUncut := by
  classical
  apply le_antisymm
  · obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin G.n → Bool)) G.uncut
    let a : ℕ → Bool := fun v => if h : v < G.n then S ⟨v, h⟩ else false
    have ha : (fun i : Fin G.n => a i.val) = S := by
      funext i; simp [a, i.isLt]
    have hc := violSet_card_cnfOf G a
    rw [ha] at hc
    unfold optDel Graph.optUncut
    rw [hS, ← hc]
    exact Nat.sInf_le ⟨_, violSet_isDeletion _ a, rfl⟩
  · have hne : {k | ∃ D : Finset (Fin (cnfOf G).length), IsDeletion (cnfOf G) D ∧ D.card = k}.Nonempty :=
      ⟨_, Finset.univ, ⟨fun _ => false, fun i hi => absurd (Finset.mem_univ i) hi⟩, rfl⟩
    obtain ⟨D, ⟨a, ha⟩, hD⟩ := Nat.sInf_mem hne
    have hsub := violSet_subset _ D a ha
    have h1 := Finset.card_le_card hsub
    rw [violSet_card_cnfOf] at h1
    unfold optDel
    rw [← hD]
    exact (Finset.inf'_le _ (Finset.mem_univ _)).trans h1

/-! ## The closure -/

theorem compPoly_fin {f g : List Bool → List Bool}
    (hf : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hg : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g)
    (h1 : ∀ k, Finite (hf.tm.Γ k)) (h2 : ∀ k, Finite (hg.tm.Γ k)) :
    ∀ k, Finite ((TM2Compose.Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

/-- **Reader B's `reading_minuncut_2cnf`** from reader B's Min-UnCut main reading and the converter. -/
theorem closure_B_minuncut_2cnf (hMU : type_of% @ReaderB.reading_minuncut_main) (c : Conv2) :
    type_of% @ReaderB.reading_minuncut_2cnf := by
  intro C hC
  set K : ℕ := ⌈C⌉₊ + 1 with hK
  have hK2 : 2 ≤ K := by
    have : 1 ≤ ⌈C⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    omega
  have hCK : C < (K : ℝ) := by
    rw [hK]; push_cast
    exact (Nat.le_ceil C).trans_lt (by linarith)
  obtain ⟨f, ⟨hf, hfin⟩, hspec⟩ := hMU K hK2
  refine ⟨c.F ∘ f, ⟨TM2Compose.Poly'.compPoly hf c.comp, compPoly_fin hf c.comp hfin c.fin⟩, ?_⟩
  intro φ
  obtain ⟨G, k, hw, hk, hyes, hno⟩ := hspec φ
  refine ⟨cnfOf G, k, ?_, hk, ?_, ?_⟩
  · simp only [Function.comp, hw, c.spec]
  · intro h; rw [optDel_cnfOf]; exact hyes h
  · intro h
    rw [optDel_cnfOf]
    have h1 := hno h
    have h2 : ((K * k : ℕ) : ℝ) < (G.optUncut : ℝ) := by exact_mod_cast h1
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast at h2
    nlinarith

end MinUncut2CNF

#print axioms MinUncut2CNF.optDel_cnfOf
#print axioms MinUncut2CNF.closure_B_minuncut_2cnf
