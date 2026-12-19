import Mathlib
import Readings.seymour
import ComparatorChallenges.SeymourSecondNeighborhood
import Closure.Seymour

/-! # O44: the first round's triangle readings with the paper's in-degree hypothesis restored (run 2026-12-19T1627Z)

`ReaderA.reading_triangle` and `ReaderB.reading_seymour_directed_triangle` (run 2026-11-27T1428Z) assume only
minimum OUT-degree ≥ n/3: that is the open triangle case of the Caccetta–Häggkvist conjecture, and the paper's
sentence (cor:directed-cycle-consequences (ii), "minimum in- and outdegree at least n/3") also assumes minimum
in-degree ≥ n/3 (adjudication `runs/2026-12-12T0628Z/adjudication/O44.md`: reader defect, the readers' excerpt
stopped before the sentence). Here each reader's own statement, with that one hypothesis added in the reader's own
notation and nothing else changed, is proved from the frozen `exists_goodVertex` (through each reader's Theorem
1.1, `TargetO.Seymour.A_of_frozen` / `B_of_frozen`).

Argument: a good vertex `v` has |N⁺(v)| ≤ |N⁺⁺(v)|. Without a directed triangle the four sets {v}, N⁺(v), N⁺⁺(v),
N⁻(v) are pairwise disjoint (w ∈ N⁺⁺(v) ∩ N⁻(v) closes v → u → w → v), so n ≥ 1 + |N⁺| + |N⁺⁺| + |N⁻|
≥ 1 + 2·n/3 + n/3. -/

namespace TargetO.SeymourTriangleIn

open Classical in
/-- The counting core, for any loopless asymmetric relation on a finite type. -/
theorem triangle_of_good {V : Type} [Fintype V] (r : V → V → Prop)
    (hloop : ∀ v, ¬ r v v) (hasym : ∀ u v, r u v → ¬ r v u) (v : V)
    (hgood : {u | r v u}.ncard ≤ {w | w ∉ ({v} ∪ {u | r v u}) ∧ ∃ u, r v u ∧ r u w}.ncard)
    (hout : Fintype.card V ≤ 3 * {u | r v u}.ncard)
    (hin : Fintype.card V ≤ 3 * {u | r u v}.ncard) :
    ∃ a b c : V, r a b ∧ r b c ∧ r c a := by
  by_contra hno
  push_neg at hno
  set N1 : Set V := {u | r v u}
  set N2 : Set V := {w | w ∉ ({v} ∪ N1) ∧ ∃ u, r v u ∧ r u w}
  set Nin : Set V := {u | r u v}
  have d12 : Disjoint N1 N2 := by
    rw [Set.disjoint_left]; intro x hx hx2; exact hx2.1 (Or.inr hx)
  have d1i : Disjoint N1 Nin := by
    rw [Set.disjoint_left]; intro x hx hxi; exact hasym _ _ hx hxi
  have d2i : Disjoint N2 Nin := by
    rw [Set.disjoint_left]; intro x hx hxi
    obtain ⟨u, hvu, hux⟩ := hx.2
    exact hno v u x hvu hux hxi
  have dv : Disjoint ({v} : Set V) (N1 ∪ N2 ∪ Nin) := by
    rw [Set.disjoint_singleton_left]
    rintro ((h | h) | h)
    · exact hloop v h
    · exact h.1 (Or.inl rfl)
    · exact hloop v h
  have hcard : 1 + N1.ncard + N2.ncard + Nin.ncard ≤ Fintype.card V := by
    have e1 : (N1 ∪ N2).ncard = N1.ncard + N2.ncard := Set.ncard_union_eq d12 (Set.toFinite _) (Set.toFinite _)
    have e2 : (N1 ∪ N2 ∪ Nin).ncard = (N1 ∪ N2).ncard + Nin.ncard :=
      Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨d1i, d2i⟩) (Set.toFinite _) (Set.toFinite _)
    have e3 : ({v} ∪ (N1 ∪ N2 ∪ Nin)).ncard = ({v} : Set V).ncard + (N1 ∪ N2 ∪ Nin).ncard :=
      Set.ncard_union_eq dv (Set.toFinite _) (Set.toFinite _)
    have hle : ({v} ∪ (N1 ∪ N2 ∪ Nin)).ncard ≤ Fintype.card V := by
      calc ({v} ∪ (N1 ∪ N2 ∪ Nin)).ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [e3, e2, e1, Set.ncard_singleton] at hle
    omega
  omega

/-- Reader A's triangle statement with the in-degree hypothesis added (A's notation: `Digraph`, `N1`). -/
def readingA_triangle_in : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V), ReaderA.IsOriented G →
    (∀ v : V, Fintype.card V ≤ 3 * (ReaderA.N1 G v).ncard) →
    (∀ v : V, Fintype.card V ≤ 3 * {u | G.Adj u v}.ncard) →
    ReaderA.HasDirectedTriangle G

/-- Reader B's triangle statement with the in-degree hypothesis added (B's notation: `OrientedGraph`, `N1`). -/
def readingB_triangle_in : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : ReaderB.OrientedGraph V),
    (∀ v, Fintype.card V ≤ 3 * (G.N1 v).ncard) →
    (∀ v, Fintype.card V ≤ 3 * {u | G.adj u v}.ncard) →
    ∃ a b c : V, G.adj a b ∧ G.adj b c ∧ G.adj c a

theorem closure_A_triangle_in (H : type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{0}) :
    readingA_triangle_in := by
  intro V _ _ G hG hout hin
  obtain ⟨v, hv⟩ := TargetO.Seymour.A_of_frozen H V G hG
  exact triangle_of_good G.Adj hG.1 hG.2 v hv (hout v) (hin v)

theorem closure_B_triangle_in (H : type_of% @OAI.SeymourSecondNeighborhood.exists_goodVertex.{0}) :
    readingB_triangle_in := by
  intro V _ _ G hout hin
  obtain ⟨v, hv⟩ := TargetO.Seymour.B_of_frozen H V G
  exact triangle_of_good G.adj G.loopless G.no_opposite v hv (hout v) (hin v)

/-- Unconditional forms, from the frozen theorem itself. -/
theorem closure_A_triangle_in' : readingA_triangle_in :=
  closure_A_triangle_in OAI.SeymourSecondNeighborhood.exists_goodVertex

theorem closure_B_triangle_in' : readingB_triangle_in :=
  closure_B_triangle_in OAI.SeymourSecondNeighborhood.exists_goodVertex

end TargetO.SeymourTriangleIn
