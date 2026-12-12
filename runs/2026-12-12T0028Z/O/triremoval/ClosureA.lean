import Closure.TriCore
import Readings.triremoval

/-!
# O93 closure, reader A (run 2026-12-12T0028Z)

Reader A's three readings follow from OpenAI's frozen `sharp_terminal_leave`. The law of the last
coordinate of reader A's trajectory (`lastLawA`) satisfies the first-step recursion of the frozen chain,
maps under `gr` to `evolve`, and stays inside the starting edge set; hence reader A's expectation of any
function of the terminal number of edges is the frozen expectation (`expect_A`).
-/

namespace TriClosure

open OAI.SharpTerminalLeave Finset Filter Topology

variable {n : ℕ}

/-- Law of the last state of reader A's trajectory of length `k` from `E`. -/
noncomputable def lastLawA (k : ℕ) (E : ReaderA.EdgeSet n) : PMF (ReaderA.EdgeSet n) :=
  (ReaderA.trajectory k E).map (fun ω => ω (Fin.last k))

theorem lastLawA_zero (E : ReaderA.EdgeSet n) : lastLawA 0 E = PMF.pure E := by
  simp [lastLawA, ReaderA.trajectory, PMF.pure_map]

theorem lastLawA_succ (k : ℕ) (E : ReaderA.EdgeSet n) :
    lastLawA (k + 1) E = (ReaderA.step E).bind (lastLawA k) := by
  unfold lastLawA
  simp only [ReaderA.trajectory]
  rw [PMF.map_bind]
  congr 1
  funext E'
  rw [PMF.map_comp]
  congr 1

theorem mk_mem_triEdges {t : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ ReaderA.triEdges t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
  simp [ReaderA.triEdges, Sym2.mk_isDiag_iff, and_assoc]

theorem triEdges_subset_iff {t : Finset (Fin n)} {E : ReaderA.EdgeSet n} :
    ReaderA.triEdges t ⊆ E ↔ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ E := by
  constructor
  · intro h a ha b hb hab
    exact h (mk_mem_triEdges.2 ⟨ha, hb, hab⟩)
  · intro h e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges.1 he
      exact h a ha b hb hab

theorem stepA_map_gr (E : ReaderA.EdgeSet n) : (ReaderA.step E).map gr = step (gr E) := by
  unfold ReaderA.step
  refine step_map_gr E (ReaderA.triangles E) ReaderA.triEdges ?_ ?_ (ReaderA.uniformOn _) ?_
  · intro t
    rw [mem_triangles_gr]
    simp only [ReaderA.triangles, mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [triEdges_subset_iff]
  · intro t a b hab
    rw [mk_mem_triEdges]
    simp [hab]
  · intro h t
    simp only [ReaderA.uniformOn, PMF.ofFinset_apply]
    split_ifs <;> rfl

theorem lastLawA_map_gr (k : ℕ) (E : ReaderA.EdgeSet n) :
    (lastLawA k E).map gr = evolve (gr E) k := by
  induction k generalizing E with
  | zero => rw [lastLawA_zero, PMF.pure_map]; rfl
  | succ k ih =>
    rw [lastLawA_succ, PMF.map_bind, evolve_succ', ← stepA_map_gr, PMF.bind_map]
    simp only [ih]
    rfl

theorem stepA_support_subset (E : ReaderA.EdgeSet n) :
    ∀ E' ∈ (ReaderA.step E).support, E' ⊆ E := by
  intro E' hE'
  unfold ReaderA.step at hE'
  split_ifs at hE' with h
  · rw [PMF.support_map] at hE'
    obtain ⟨t, _, rfl⟩ := hE'
    exact sdiff_subset
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hE'
    rw [hE']

theorem lastLawA_support_subset (k : ℕ) (E : ReaderA.EdgeSet n) :
    ∀ E' ∈ (lastLawA k E).support, E' ⊆ E := by
  induction k generalizing E with
  | zero =>
    intro E' hE'
    rw [lastLawA_zero, PMF.support_pure, Set.mem_singleton_iff] at hE'
    rw [hE']
  | succ k ih =>
    intro E' hE'
    rw [lastLawA_succ, PMF.mem_support_bind_iff] at hE'
    obtain ⟨E'', h1, h2⟩ := hE'
    exact (ih E'' E' h2).trans (stepA_support_subset E E'' h1)

theorem gr_completeEdges : gr (ReaderA.completeEdges n) = completeGraph n :=
  gr_complete (fun a b hab => by simp [ReaderA.completeEdges, Sym2.mk_isDiag_iff, hab])

/-- **Core lemma (reader A).** Reader A's expectation of any function of the terminal number of edges is
the frozen expectation. -/
theorem expect_A (g : ℕ → ℝ) :
    ReaderA.expect (ReaderA.removalProcess n) (fun ω => g (ReaderA.F n ω))
      = expectation n (fun G => g G.card) := by
  unfold ReaderA.expect ReaderA.F
  rw [← sum_map_toReal (ReaderA.removalProcess n) (fun ω => ω (Fin.last _)) (fun E => g E.card)]
  refine expect_eq_of_map (lastLawA (ReaderA.horizon n) (ReaderA.completeEdges n)) ?_ ?_ g
  · rw [lastLawA_map_gr, gr_completeEdges]
    rfl
  · intro E hE e he
    have := lastLawA_support_subset _ _ E hE he
    simp only [ReaderA.completeEdges, mem_filter] at this
    exact this.2

theorem A_L2 (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderA.reading_L2 := by
  refine H.1.congr (fun n => ?_)
  let g : ℕ → ℝ := fun m => ((m : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) - ReaderA.c₀) ^ 2
  calc expectation n (fun G => (normalizedLeave n G - sharpConstant) ^ 2)
      = expectation n (fun G => g G.card) := rfl
    _ = ReaderA.expect (ReaderA.removalProcess n) (fun ω => g (ReaderA.F n ω)) := (expect_A g).symm
    _ = _ := rfl

theorem A_prob (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderA.reading_in_probability := by
  intro ε hε
  refine (H.2.1 ε hε).congr (fun n => ?_)
  let g : ℕ → ℝ := fun m => if ε < |(m : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) - ReaderA.c₀| then 1 else 0
  calc probability n (fun G => ε < |normalizedLeave n G - sharpConstant|)
      = expectation n (fun G => g G.card) := by
        unfold probability expectation
        refine Finset.sum_congr rfl (fun G _ => ?_)
        congr 1
    _ = ReaderA.expect (ReaderA.removalProcess n) (fun ω => g (ReaderA.F n ω)) := (expect_A g).symm
    _ = _ := by
        unfold ReaderA.prob ReaderA.expect
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        simp only [g, ReaderA.normLeave]
        by_cases h : ε < |(ReaderA.F n ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) - ReaderA.c₀| <;> simp [h]

theorem A_expect (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderA.reading_expectation := by
  refine H.2.2.congr (fun n => ?_)
  calc expectation n (fun G => (G.card : ℝ)) / normalization n
      = ReaderA.expect (ReaderA.removalProcess n) (fun ω => (fun m : ℕ => (m : ℝ)) (ReaderA.F n ω))
          / normalization n := by rw [expect_A]
    _ = _ := rfl

end TriClosure

#print axioms TriClosure.A_L2
#print axioms TriClosure.A_prob
#print axioms TriClosure.A_expect
