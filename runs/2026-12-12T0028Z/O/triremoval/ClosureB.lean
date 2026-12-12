import Closure.TriCore
import Readings.triremoval

/-!
# O93 closure, reader B (run 2026-12-12T0028Z): reader B's three readings follow from the frozen theorem

Reader B's chain `lawAfter n k` maps under `gr` to the frozen `evolve (completeGraph n) k`, and is supported on
subsets of `completeEdges n` (diagonal-free). Its terminal leave law `leaveLaw n` is a PMF on `ℕ`; factoring the
card map through `Fin (M + 1)` (`M = #Sym2 (Fin n)`), the Bochner integral of any `g : ℕ → ℝ` against
`(leaveLaw n).toMeasure` is the frozen `expectation n (fun G => g G.card)` (`B_integral`).
-/

namespace TriClosure

open OAI.SharpTerminalLeave Finset Filter Topology MeasureTheory

theorem B_edgesOf_mem {n : ℕ} (t : Finset (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    s(a, b) ∈ ReaderB.edgesOf t ↔ a ∈ t ∧ b ∈ t := by
  simp only [ReaderB.edgesOf, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, _⟩, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
  · rintro ⟨ha, hb⟩; exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

theorem B_mem_triangles {n : ℕ} (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) :
    t ∈ ReaderB.triangles E ↔ t ∈ triangles (gr E) := by
  rw [mem_triangles_gr]
  simp [ReaderB.triangles, mem_powersetCard]

theorem B_step_map {n : ℕ} (E : Finset (Sym2 (Fin n))) : (ReaderB.step E).map gr = step (gr E) := by
  unfold ReaderB.step
  exact step_map_gr E _ _ (B_mem_triangles E) (fun t a b hab => B_edgesOf_mem t a b hab) _
    (fun h t => by rw [PMF.ofFinset_apply])

theorem B_complete_mem {n : ℕ} (a b : Fin n) (hab : a ≠ b) : s(a, b) ∈ ReaderB.completeEdges n := by
  simp only [ReaderB.completeEdges, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  exact ⟨a, b, hab, rfl⟩

theorem B_complete_nodiag {n : ℕ} (e : Sym2 (Fin n)) (he : e ∈ ReaderB.completeEdges n) : ¬ e.IsDiag := by
  simp only [ReaderB.completeEdges, mem_image, mem_filter, mem_univ, true_and, Prod.exists] at he
  obtain ⟨a, b, hab, rfl⟩ := he
  exact fun h => hab (Sym2.mk_isDiag_iff.1 h)

/-- Reader B's law after `k` steps maps under `gr` to the frozen chain. -/
theorem B_lawAfter_map (n k : ℕ) : (ReaderB.lawAfter n k).map gr = evolve (completeGraph n) k := by
  induction k with
  | zero =>
    rw [ReaderB.lawAfter, evolve, PMF.pure_map, gr_complete B_complete_mem]
  | succ k ih =>
    rw [ReaderB.lawAfter, evolve, ← ih, PMF.map_bind, PMF.bind_map]
    congr 1
    funext E
    exact B_step_map E

/-- Every supported state of reader B's chain is a subset of the complete edge set. -/
theorem B_lawAfter_support (n k : ℕ) :
    ∀ E ∈ (ReaderB.lawAfter n k).support, E ⊆ ReaderB.completeEdges n := by
  induction k with
  | zero =>
    intro E hE
    rw [ReaderB.lawAfter, PMF.support_pure, Set.mem_singleton_iff] at hE
    rw [hE]
  | succ k ih =>
    intro E hE
    rw [ReaderB.lawAfter, PMF.mem_support_bind_iff] at hE
    obtain ⟨E', hE', hE⟩ := hE
    refine Subset.trans ?_ (ih E' hE')
    unfold ReaderB.step at hE
    split_ifs at hE with h
    · rw [PMF.support_map] at hE
      obtain ⟨t, _, rfl⟩ := hE
      exact sdiff_subset
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hE
      rw [hE]

/-- **Core lemma (reader B).** The integral of any function of the leave against reader B's leave law is the
frozen expectation. -/
theorem B_integral (n : ℕ) (g : ℕ → ℝ) :
    ∫ k, g k ∂(ReaderB.leaveLaw n).toMeasure = expectation n (fun G => g G.card) := by
  let M := Fintype.card (Sym2 (Fin n))
  let c : Finset (Sym2 (Fin n)) → Fin (M + 1) :=
    fun E => ⟨E.card, Nat.lt_succ_of_le (card_le_univ E)⟩
  have hL : ReaderB.leaveLaw n = ((ReaderB.terminalLaw n).map c).map Fin.val := by
    rw [ReaderB.leaveLaw, PMF.map_comp]; rfl
  have hval : Measurable (Fin.val : Fin (M + 1) → ℕ) := Measurable.of_discrete
  rw [hL, ← PMF.toMeasure_map (hf := hval),
    integral_map hval.aemeasurable Measurable.of_discrete.aestronglyMeasurable, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul]
  rw [sum_map_toReal (ReaderB.terminalLaw n) c (fun i => g i.val)]
  exact expect_eq_of_map _ (B_lawAfter_map n _)
    (fun E hE e he => B_complete_nodiag e (B_lawAfter_support n _ E hE he)) g

theorem B_L2 (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderB.reading_L2_convergence := by
  refine H.1.congr (fun n => ?_)
  rw [B_integral]
  rfl

theorem B_expect (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderB.reading_expectation := by
  refine H.2.2.congr (fun n => ?_)
  rw [B_integral]
  rfl

theorem B_prob (H : type_of% @OAI.SharpTerminalLeave.sharp_terminal_leave) :
    type_of% @ReaderB.reading_in_probability := by
  intro ε hε
  have key : ∀ n : ℕ, ENNReal.ofReal (probability n (fun G => ε < |normalizedLeave n G - sharpConstant|)) =
      (ReaderB.leaveLaw n).toMeasure
        {k : ℕ | ε < |(k : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) - ReaderB.leaveConst|} := by
    intro n
    set S := {k : ℕ | ε < |(k : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) - ReaderB.leaveConst|}
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ReaderB.leaveLaw n).toMeasure S), ← measureReal_def,
      ← integral_indicator_one MeasurableSet.of_discrete, B_integral]
    unfold probability expectation
    congr 1
  have h := ENNReal.tendsto_ofReal (H.2.1 ε hε)
  rw [ENNReal.ofReal_zero] at h
  exact h.congr key

end TriClosure

#print axioms TriClosure.B_L2
#print axioms TriClosure.B_prob
#print axioms TriClosure.B_expect
