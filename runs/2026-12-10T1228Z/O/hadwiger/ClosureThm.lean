import Mathlib
import Readings.Hadwiger
import ComparatorChallenges.HadwigerCounterexample

/-! # Target O, family O41 (Hadwiger counterexample): Theorem 1.1 closures (run 2026-12-10T1228Z).
Frozen statement taken with `type_of%`, never retyped. Every reader's Theorem 1.1 follows from the frozen
`exists_counterexamples`. Bridge: a readers' connected matching `M : Finset (Sym2 V)` maps injectively
(`e ↦ {v | v ∈ e}` as a finset) to a frozen touching matching of the same size, so every reader matching
has size at most the frozen `connectedMatchingNumber`; the frozen `sSup` is bounded above (a touching matching
is a finset of `Finset V`, so its size is at most `|Finset V|`), hence a genuine upper bound. Reader A's
`indepNumber` (a `Finset.sup`) is at most Mathlib's `indepNum`; B and C use `indepNum` itself. B's `IsCmNumber`
is witnessed by the maximum over the finite family of B-matchings. Comparisons pass from `ℚ` to `ℝ` through
`100 * cm < m` in `ℕ`. -/

namespace TargetO.HadwigerThm

open OAI.HadwigerMatching

variable {V : Type} [Fintype V]

/-- The endpoint set of an unordered pair, as a finset. -/
noncomputable def ends (e : Sym2 V) : Finset V := by
  classical exact Finset.univ.filter (fun v => v ∈ e)

theorem mem_ends {e : Sym2 V} {v : V} : v ∈ ends e ↔ v ∈ e := by
  classical
  unfold ends
  simp

theorem ends_inj : Function.Injective (ends : Sym2 V → Finset V) := by
  intro e f h
  apply Sym2.ext
  intro x
  rw [← mem_ends, ← mem_ends, h]

theorem ends_edge (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (ends e).card = 2 ∧ G.IsClique (ends e : Set V) := by
  classical
  revert he
  refine Sym2.ind (fun u v => ?_) e
  intro hadj
  rw [SimpleGraph.mem_edgeSet] at hadj
  have hends : ends s(u, v) = {u, v} := by
    ext x
    rw [mem_ends, Sym2.mem_iff]
    simp
  rw [hends]
  refine ⟨Finset.card_pair hadj.ne, ?_⟩
  rw [Finset.coe_pair, SimpleGraph.isClique_pair]
  exact fun _ => hadj

theorem bdd_cm (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ M : Finset (Finset V), IsTouchingMatching G M ∧ M.card = n} :=
  ⟨Fintype.card (Finset V), by
    rintro n ⟨M, -, rfl⟩
    exact Finset.card_le_univ M⟩

/-- Core bridge: an edge matching (pairwise disjoint, pairwise touching edges of `G`) has size at most the
frozen connected matching number. -/
theorem card_le_cm (G : SimpleGraph V) (M : Finset (Sym2 V))
    (he : ∀ e ∈ M, e ∈ G.edgeSet)
    (hd : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, v ∈ e → v ∉ f)
    (ht : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∃ u ∈ e, ∃ v ∈ f, G.Adj u v) :
    M.card ≤ connectedMatchingNumber G := by
  classical
  apply le_csSup (bdd_cm G)
  refine ⟨M.image ends, ⟨?_, ?_, ?_⟩, Finset.card_image_of_injective _ ends_inj⟩
  · intro x hx
    obtain ⟨e, heM, rfl⟩ := Finset.mem_image.1 hx
    exact ends_edge G e (he e heM)
  · intro x hx y hy hxy
    obtain ⟨e, heM, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨f, hfM, rfl⟩ := Finset.mem_image.1 hy
    have hef : e ≠ f := fun h => hxy (h ▸ rfl)
    exact Finset.disjoint_left.2 fun {v} hv hv' =>
      hd e heM f hfM hef v (mem_ends.1 hv) (mem_ends.1 hv')
  · intro x hx y hy hxy
    obtain ⟨e, heM, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨f, hfM, rfl⟩ := Finset.mem_image.1 hy
    have hef : e ≠ f := fun h => hxy (h ▸ rfl)
    obtain ⟨u, hu, v, hv, huv⟩ := ht e heM f hfM hef
    exact ⟨u, mem_ends.2 hu, v, mem_ends.2 hv, huv⟩

/-- From the frozen `ℚ` bound to the readers' `ℝ` bound. -/
theorem real_lt {c k m : ℕ} (hc : c ≤ k) (h : (k : ℚ) < (m : ℚ) / 100) : (c : ℝ) < (m : ℝ) / 100 := by
  have h1 : ((100 * k : ℕ) : ℚ) < (m : ℚ) := by push_cast; linarith
  have h2 : 100 * k < m := by exact_mod_cast h1
  have h3 : ((100 * k : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast h2
  have h4 : (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
  push_cast at h3
  linarith

theorem A_indep (G : SimpleGraph V) : ReaderA.indepNumber G ≤ G.indepNum := by
  unfold ReaderA.indepNumber ReaderA.indepSets
  refine Finset.sup_le fun s hs => ?_
  classical
  have hs' : s ∈ Finset.univ.filter (fun s : Finset V => G.IsIndepSet (↑s : Set V)) := by convert hs
  exact (Finset.mem_filter.1 hs').2.card_le_indepNum

theorem A_cm (G : SimpleGraph V) : ReaderA.cm G ≤ connectedMatchingNumber G := by
  unfold ReaderA.cm
  refine Finset.sup_le fun M hM => ?_
  classical
  have hM' : M ∈ Finset.univ.filter (fun M : Finset (Sym2 V) => ReaderA.IsConnectedMatching G M) := by
    convert hM
  obtain ⟨he, hd, ht⟩ := (Finset.mem_filter.1 hM').2
  exact card_le_cm G M he hd ht

/-- A predicate on finsets of a finite type that holds for `∅` has a member of maximum size. -/
theorem exists_max {α : Type} [Fintype α] (P : Finset α → Prop) (h0 : P ∅) :
    ∃ M, P M ∧ ∀ M', P M' → M'.card ≤ M.card := by
  classical
  have hne : (Finset.univ.filter P).Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨M, hMS, hMeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨M, (Finset.mem_filter.1 hMS).2, fun M' hM' => ?_⟩
  rw [← hMeq]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hM'⟩)

theorem B_cm (G : SimpleGraph V) :
    ∃ c : ℕ, ReaderB.IsCmNumber G c ∧ c ≤ connectedMatchingNumber G := by
  have h0 : ReaderB.IsConnectedMatching G ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
  obtain ⟨M, hM, hmax⟩ :=
    exists_max (fun M : Finset (Sym2 V) => ReaderB.IsConnectedMatching G (M : Set (Sym2 V))) h0
  refine ⟨M.card, ⟨⟨M, hM, rfl⟩, hmax⟩, ?_⟩
  obtain ⟨he, hd, ht⟩ := hM
  exact card_le_cm G M (fun e h => he e h)
    (fun e h f h' hne' v hv hv' => Set.disjoint_left.1 (hd e h f h' hne') hv hv')
    (fun e h f h' hne' => ht e h f h' hne')

theorem C_cm (G : SimpleGraph V) : ReaderC.cm G ≤ connectedMatchingNumber G := by
  unfold ReaderC.cm
  refine csSup_le ⟨0, ∅, rfl, by refine ⟨?_, ?_, ?_⟩ <;> simp⟩ ?_
  rintro k ⟨M, rfl, he, hd, ht⟩
  exact card_le_cm G M he hd (fun e h f h' hne' => by
    obtain ⟨u, hu, v, hv, huv⟩ := ht e h f h' hne'
    exact ⟨u, hu, v, hv, huv⟩)

theorem A_thm (H : type_of% @OAI.HadwigerCounterexample.exists_counterexamples) :
    type_of% @ReaderA.reading_thm_1_1 := by
  intro N
  obtain ⟨m, hm, G, hα, hcm, -⟩ := H N
  exact ⟨m, le_trans (le_max_left _ _) hm, G, (A_indep G).trans hα, real_lt (A_cm G) hcm⟩

theorem B_thm (H : type_of% @OAI.HadwigerCounterexample.exists_counterexamples) :
    type_of% @ReaderB.reading_thm_1_1 := by
  intro N
  obtain ⟨m, hm, G, hα, hcm, -⟩ := H N
  obtain ⟨c, hc, hle⟩ := B_cm G
  exact ⟨m, le_trans (le_max_left _ _) hm, G, hα, c, hc, real_lt hle hcm⟩

theorem C_thm (H : type_of% @OAI.HadwigerCounterexample.exists_counterexamples) :
    type_of% @ReaderC.reading_thm_1_1 := by
  intro N
  obtain ⟨m, hm, G, hα, hcm, -⟩ := H N
  have h5 : 5 ≤ m := le_trans (le_max_right N 5) hm
  exact ⟨m, le_trans (le_max_left _ _) hm, by omega, G, hα, real_lt (C_cm G) hcm⟩

end TargetO.HadwigerThm

#print axioms TargetO.HadwigerThm.A_thm
#print axioms TargetO.HadwigerThm.B_thm
#print axioms TargetO.HadwigerThm.C_thm
