import Readings.massaction
import ComparatorChallenges.MassAction

/-! # Target O, family O79 (scope document 149): readers A, B, C closed against the frozen statement
`OAI.Problem326.global_bounded_persistent_solution` (run 2026-12-02T0428Z).

Links: (1) networks, weak reversibility and the mass-action field are the frozen ones (reader B's `ReflTransGen` is
`TransGen` because a reaction joins distinct complexes; readers B and C index rates by pairs, positive on reactions,
and sum over the reaction `Finset`). (2) Solutions: all readers ask for the derivative within `[0, ∞)` at every
`t ≥ 0` (one-sided at `0`); the frozen notion asks for the two-sided derivative at every `t ≥ 0`. A frozen solution is
a reader's solution; conversely a reader's solution, continued to negative times by the tangent line
`x0 + t • f(x0)` (`extend`), is a frozen solution equal to it on `[0, ∞)`, so the frozen bound covers every reader
solution. -/

open OAI.Problem326 Set

namespace TargetO.MassAction

variable {d : ℕ}

/-- Continue a forward solution to negative times by its tangent line at `0`. -/
noncomputable def extend (v : Fin d → ℝ) (x : ℝ → Fin d → ℝ) : ℝ → Fin d → ℝ :=
  fun t => if 0 ≤ t then x t else x 0 + t • v

theorem extend_of_nonneg (v : Fin d → ℝ) (x : ℝ → Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) : extend v x t = x t := by
  simp [extend, ht]

/-- A solution in the readers' (one-sided at `0`) sense, extended, is a frozen solution. -/
theorem extend_hasDerivAt (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : ℝ → Fin d → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (F (x t)) (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (extend (F (x 0)) x) (F (extend (F (x 0)) x t)) t := by
  rw [extend_of_nonneg _ _ ht]
  rcases ht.lt_or_eq with ht | rfl
  · have h := (hx t ht.le).hasDerivAt (Ici_mem_nhds ht)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact extend_of_nonneg _ _ (le_of_lt hs)
  · have hr : HasDerivWithinAt (extend (F (x 0)) x) (F (x 0)) (Ici 0) 0 :=
      (hx 0 le_rfl).congr (fun s hs => extend_of_nonneg _ _ hs) (extend_of_nonneg _ _ le_rfl)
    have hl : HasDerivWithinAt (extend (F (x 0)) x) (F (x 0)) (Iic 0) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => x 0 + s • F (x 0)) (F (x 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F (x 0))).const_add (x 0)
      refine hlin.hasDerivWithinAt.congr (fun s hs => ?_) (by simp [extend])
      by_cases h0 : 0 ≤ s
      · have : s = 0 := le_antisymm hs h0
        subst this; simp [extend]
      · simp [extend, h0]
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-! ## Reader A -/

def netA (N : ReaderA.ReactionNetwork d) : ReactionNetwork d where
  complexes := N.complexes
  reactions := N.reactions
  source_mem e he := (N.reactions_subset e he).1
  target_mem e he := (N.reactions_subset e he).2.1
  source_ne_target e he := (N.reactions_subset e he).2.2

theorem field_A (N : ReaderA.ReactionNetwork d) (κ : N.reactions → ℝ) (x : Fin d → ℝ) :
    ReaderA.massActionField N κ x = massAction (netA N) κ x := by
  funext i
  simp only [ReaderA.massActionField, massAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ReaderA.reactionVector, ReaderA.monomial, monomial]
  rfl

theorem closure_A (hF : type_of% @global_bounded_persistent_solution) : type_of% @ReaderA.reading_thm_main := by
  intro d hd N hN κ hκ x0 hx0
  obtain ⟨ε, hε0, hε1, ⟨x, hx0', hx⟩, hall⟩ := hF d (netA N) κ (by omega) (fun e => hN e.1 e.2) hκ x0 hx0
  refine ⟨⟨x, hx0', fun t ht => ?_⟩, ε, hε0, hε1, fun y ⟨hy0, hy⟩ t ht i => ?_⟩
  · rw [field_A]; exact (hx t ht).hasDerivWithinAt
  · have hy' : ∀ t, 0 ≤ t → HasDerivWithinAt y (massAction (netA N) κ (y t)) (Ici 0) t := fun t ht => by
      rw [← field_A]; exact hy t ht
    have hsol : IsGlobalForwardSolution (netA N) κ x0 (extend (massAction (netA N) κ (y 0)) y) :=
      ⟨by rw [extend_of_nonneg _ _ le_rfl, hy0], extend_hasDerivAt _ y hy'⟩
    have := hall _ hsol t ht i
    rwa [extend_of_nonneg _ _ ht] at this

/-! ## Readers B and C (rates on pairs) -/

theorem transGen_of_refl {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) (hab : a ≠ b) :
    Relation.TransGen r a b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact absurd h.symm hab
  · exact h

def netB (N : ReaderB.Network d) : ReactionNetwork d where
  complexes := N.complexes
  reactions := N.reactions
  source_mem e he := (N.mem e he).1
  target_mem e he := (N.mem e he).2.1
  source_ne_target e he := (N.mem e he).2.2

theorem field_B (N : ReaderB.Network d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) :
    N.field κ x = massAction (netB N) (fun e => κ e.1) x := by
  funext i
  simp only [ReaderB.Network.field, massAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial]
  rw [← Finset.sum_coe_sort]
  rfl

theorem closure_B (hF : type_of% @global_bounded_persistent_solution) : type_of% @ReaderB.readingMain := by
  intro d hd N hN κ hκ x0 hx0
  obtain ⟨ε, hε0, hε1, ⟨x, hx0', hx⟩, hall⟩ := hF d (netB N) (fun e => κ e.1) (by omega)
    (fun e => transGen_of_refl (hN e.1 e.2) (N.mem e.1 e.2).2.2.symm) (fun e => hκ e.1 e.2) x0 hx0
  refine ⟨⟨x, hx0', fun t ht => ?_⟩, ε, hε0, hε1, fun y ⟨hy0, hy⟩ t ht i => ?_⟩
  · rw [field_B]; exact (hx t ht).hasDerivWithinAt
  · have hy' : ∀ t, 0 ≤ t → HasDerivWithinAt y (massAction (netB N) (fun e => κ e.1) (y t)) (Ici 0) t :=
      fun t ht => by rw [← field_B]; exact hy t ht
    have hsol : IsGlobalForwardSolution (netB N) (fun e => κ e.1) x0
        (extend (massAction (netB N) (fun e => κ e.1) (y 0)) y) :=
      ⟨by rw [extend_of_nonneg _ _ le_rfl, hy0], extend_hasDerivAt _ y hy'⟩
    have := hall _ hsol t ht i
    rwa [extend_of_nonneg _ _ ht] at this

def netC (N : ReaderC.Network d) : ReactionNetwork d where
  complexes := N.C
  reactions := N.R
  source_mem e he := (N.R_sub e he).1
  target_mem e he := (N.R_sub e he).2.1
  source_ne_target e he := (N.R_sub e he).2.2

theorem field_C (N : ReaderC.Network d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (x : Fin d → ℝ) :
    ReaderC.massActionField N κ x = massAction (netC N) (fun e => κ e.1) x := by
  funext i
  simp only [ReaderC.massActionField, massAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial]
  rw [← Finset.sum_coe_sort]
  rfl

theorem closure_C (hF : type_of% @global_bounded_persistent_solution) : type_of% @ReaderC.reading_O79_thm11 := by
  intro d hd N hN κ hκ x0 hx0
  obtain ⟨ε, hε0, hε1, ⟨x, hx0', hx⟩, hall⟩ := hF d (netC N) (fun e => κ e.1) (by omega)
    (fun e => hN e.1 e.2) (fun e => hκ e.1 e.2) x0 hx0
  refine ⟨⟨x, hx0', fun t ht => ?_⟩, fun y ⟨hy0, hy⟩ => ⟨ε, hε0, hε1, fun t ht i => ?_⟩⟩
  · rw [field_C]; exact (hx t ht).hasDerivWithinAt
  · have hy' : ∀ t, 0 ≤ t → HasDerivWithinAt y (massAction (netC N) (fun e => κ e.1) (y t)) (Ici 0) t :=
      fun t ht => by rw [← field_C]; exact hy t ht
    have hsol : IsGlobalForwardSolution (netC N) (fun e => κ e.1) x0
        (extend (massAction (netC N) (fun e => κ e.1) (y 0)) y) :=
      ⟨by rw [extend_of_nonneg _ _ le_rfl, hy0], extend_hasDerivAt _ y hy'⟩
    have := hall _ hsol t ht i
    rwa [extend_of_nonneg _ _ ht] at this

end TargetO.MassAction

#print axioms TargetO.MassAction.closure_A
#print axioms TargetO.MassAction.closure_B
#print axioms TargetO.MassAction.closure_C
