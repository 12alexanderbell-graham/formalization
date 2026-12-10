import Mathlib
import ComparatorChallenges.SeymourSecondNeighborhood

/-! # Helpers for the O44 cycles-corollary closures (run 2026-12-10T0828Z)

Reader-independent forms of the manuscript's argument (cycles.tex): the frozen theorem
`OAI.SeymourSecondNeighborhood.exists_goodVertex` is applied to a relation `r` and its first and second
out-neighbourhoods are matched with any Finsets having the same members, so each reader only supplies
membership lemmas for its own definitions. With no directed triangle, `N_2^+(v) ⊆ Z(v)`; the good vertex
gives `d^+(v) ≤ |Z(v)|`, and `{v}, N_1^+(v), N_1^-(v), Z(v)` are disjoint, so `2 d^+(v) + d^-(v) ≤ n - 1`. -/

namespace SeymourCycLemmas

open OAI.SeymourSecondNeighborhood

universe u

/-- The frozen theorem, read through arbitrary Finsets with the members of `N_1^+(v)` and `N_2^+(v)`. -/
theorem good_of_frozen (H : type_of% @exists_goodVertex.{u}) {V : Type u} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hl : ∀ v, ¬ r v v) (ha : ∀ u v, r u v → ¬ r v u)
    (O N2 : V → Finset V) (hO : ∀ v w, w ∈ O v ↔ r v w)
    (hN2 : ∀ v w, w ∈ N2 v ↔ (w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)) :
    ∃ v, (O v).card ≤ (N2 v).card := by
  classical
  obtain ⟨v, hv⟩ := @H V _ (Classical.decEq V) _ r ⟨hl, fun h => ha _ _ h⟩
  refine ⟨v, ?_⟩
  have e1 : O v = firstNeighbors r v := by
    ext w; rw [hO]; simp [firstNeighbors]
  have e2 : N2 v = secondNeighbors r v := by
    ext w; rw [hN2]; simp [secondNeighbors]
  rw [e1, e2]; exact hv

/-- Item (i) of the cycles corollary, for any Finsets with the members of `N_1^+`, `N_1^-`, `Z`. -/
theorem cycles_core (H : type_of% @exists_goodVertex.{u}) {V : Type u} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hl : ∀ v, ¬ r v v) (ha : ∀ u v, r u v → ¬ r v u)
    (hno : ∀ a b c, r a b → r b c → ¬ r c a)
    (O I Z : V → Finset V) (hO : ∀ v w, w ∈ O v ↔ r v w) (hI : ∀ v w, w ∈ I v ↔ r w v)
    (hZ : ∀ v w, w ∈ Z v ↔ (w ≠ v ∧ ¬ r v w ∧ ¬ r w v)) :
    ∃ v, (O v).card ≤ (Z v).card ∧ 2 * (O v).card + (I v).card ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v, hv⟩ := good_of_frozen H r hl ha O
    (fun v => Finset.univ.filter (fun w => w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)) hO
    (fun v w => by simp)
  have hsub : Finset.univ.filter (fun w => w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w) ⊆ Z v := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨h1, h2, u, h3, h4⟩ := hw
    exact (hZ v w).2 ⟨h1, h2, hno v u w h3 h4⟩
  have hOZ : (O v).card ≤ (Z v).card := hv.trans (Finset.card_le_card hsub)
  refine ⟨v, hOZ, ?_⟩
  have dOI : Disjoint (O v) (I v) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact ha _ _ ((hO v w).1 h1) ((hI v w).1 h2)
  have dOIZ : Disjoint (O v ∪ I v) (Z v) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hz := (hZ v w).1 h2
    rcases Finset.mem_union.1 h1 with h | h
    · exact hz.2.1 ((hO v w).1 h)
    · exact hz.2.2 ((hI v w).1 h)
  have hv' : v ∉ O v ∪ I v ∪ Z v := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hl v ((hO v v).1 h)
      · exact hl v ((hI v v).1 h)
    · exact ((hZ v v).1 h).1 rfl
  have hcard : (insert v (O v ∪ I v ∪ Z v)).card = (O v).card + (I v).card + (Z v).card + 1 := by
    rw [Finset.card_insert_of_notMem hv', Finset.card_union_of_disjoint dOIZ,
      Finset.card_union_of_disjoint dOI]
  have hle := Finset.card_le_univ (insert v (O v ∪ I v ∪ Z v))
  omega

/-- From the real hypothesis `n/3 ≤ a` to the natural `n ≤ 3a`. -/
theorem nat_le_of_real_div {n a : ℕ} (h : (n : ℝ) / 3 ≤ (a : ℝ)) : n ≤ 3 * a := by
  have h' : (n : ℝ) ≤ 3 * (a : ℝ) := by linarith
  exact_mod_cast h'

/-- Item (ii) arithmetic: the bound of item (i) is impossible when both minimum degrees are `≥ n/3`. -/
theorem cycles_ii_arith {n a b dp dm : ℕ} (hn : 1 ≤ n) (ha : n ≤ 3 * a) (hb : n ≤ 3 * b)
    (hdp : a ≤ dp) (hdm : b ≤ dm) (h : 2 * dp + dm ≤ n - 1) : False := by
  omega

/-- In an oriented relation the vertices of a closed 3-walk `a → b → c → a` are distinct. -/
theorem tri_distinct {V : Type u} (r : V → V → Prop) (hl : ∀ v, ¬ r v v) (ha : ∀ u v, r u v → ¬ r v u)
    {a b c : V} (hab : r a b) (hbc : r b c) (_hca : r c a) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hl _ hab
  · rintro rfl; exact hl _ hbc
  · rintro rfl; exact ha _ _ hab hbc

end SeymourCycLemmas
