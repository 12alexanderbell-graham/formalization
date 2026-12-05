import Closure.MCBNorm
import Closure.MCEIface

/-!
# O155 reader C, `reading_maxcut_gap`: the semantic normalisation (run 2026-12-05T0228Z, fork F)

`normC S`: reader C's edge-list graph of OpenAI's scaled graph `S`: `n + 1` vertices, every edge `u < v` of the table
with weight `1/M`, then `P` loops `(n, n)` of weight `1/M` (`M = max scale E`, `P = M - E`). Proved: it is a
probability distribution on its edges (`normC_dist`) and its maximum cut is `maxCut / M` (`normC_maxCut`).
-/

open OAI OAI.OptimalMaxCut Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MCB

/-- Counting the table's edges with a side condition, as a double sum over `Fin n`. -/
theorem countP_edgesOf (n : ℕ) (tbl : List Bool) (p : ℕ → ℕ → Bool) :
    (edgesOf n tbl).countP (fun e => p e.1 e.2) =
      ∑ u : Fin n, ∑ v : Fin n,
        if (u : ℕ) < v ∧ tbl.getD (u * n + v) false = true ∧ p u v = true then 1 else 0 := by
  unfold edgesOf
  rw [List.countP_flatMap, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp, List.countP_map, List.countP_filter, List.filter_map, List.countP_map]
  rw [countP_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases h1 : (u : ℕ) < v <;> by_cases h2 : tbl.getD (u * n + v) false = true <;>
    by_cases h3 : p u v = true <;> simp [h1, h2, h3]

theorem countP_edgesOf_table (G : Graph) (p : ℕ → ℕ → Bool) :
    (edgesOf G.vertices (MCGap.table G)).countP (fun e => p e.1 e.2) =
      ∑ u : Fin G.vertices, ∑ v : Fin G.vertices,
        if u < v ∧ G.adj u v = true ∧ p u v = true then 1 else 0 := by
  rw [countP_edgesOf]
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
  rw [table_getD]; rfl

theorem edgesOf_length (G : Graph) :
    (edgesOf G.vertices (MCGap.table G)).length = MCGap.edgeCount G := by
  have h := countP_edgesOf_table G (fun _ _ => true)
  rw [List.countP_true] at h
  rw [h]; unfold MCGap.edgeCount; simp

theorem mem_edgesOf {n : ℕ} {tbl : List Bool} {e : ℕ × ℕ} (h : e ∈ edgesOf n tbl) : e.1 < n ∧ e.2 < n := by
  unfold edgesOf at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h
  obtain ⟨u, hu, v, ⟨hv, _⟩, rfl⟩ := h
  exact ⟨hu, hv⟩

/-- **Reader C's normalised graph.** -/
def normC (S : ScaledGraph) : ReaderC.WGraph where
  n := S.graph.vertices + 1
  edges := (edgesOf S.graph.vertices (MCGap.table S.graph)).map
      (fun e => (e.1, e.2, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ))) ++
    List.replicate (Pv S.scale (MCGap.table S.graph))
      (S.graph.vertices, S.graph.vertices, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ))

theorem normC_length (S : ScaledGraph) : (normC S).edges.length = Mv S.scale (MCGap.table S.graph) := by
  simp [normC, edgesOf_length, E_add_P]

/-- **Probability distribution.** -/
theorem normC_dist (S : ScaledGraph) : (normC S).IsDistribution := by
  have hM : (0 : ℚ) < Mv S.scale (MCGap.table S.graph) := by exact_mod_cast Mv_pos S
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [normC, List.mem_append, List.mem_map, List.mem_replicate] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨_, rfl⟩
    · have := mem_edgesOf hx
      exact ⟨by simp only [normC]; omega, by simp only [normC]; omega, by positivity⟩
    · exact ⟨by simp [normC], by simp [normC], by positivity⟩
  · have : ∀ e ∈ (normC S).edges, e.2.2 = 1 / (Mv S.scale (MCGap.table S.graph) : ℚ) := by
      intro e he
      simp only [normC, List.mem_append, List.mem_map, List.mem_replicate] at he
      rcases he with ⟨x, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, normC_length,
      nsmul_eq_mul]
    field_simp

/-- The cut weight of a vertex set `X`: the crossing table edges, each `1/M`. -/
theorem cutWeight_normC (S : ScaledGraph) (X : Finset ℕ) :
    (normC S).cutWeight X =
      (S.graph.cutSize (fun u => decide ((u : ℕ) ∈ X)) : ℚ) / (Mv S.scale (MCGap.table S.graph) : ℚ) := by
  unfold ReaderC.WGraph.cutWeight normC
  rw [List.filter_append]
  have hloop : (List.replicate (Pv S.scale (MCGap.table S.graph))
      (S.graph.vertices, S.graph.vertices, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ))).filter
        (fun e => decide ((e.1 ∈ X) ≠ (e.2.1 ∈ X))) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he
    rw [List.eq_of_mem_replicate he]; simp
  rw [hloop, List.append_nil, List.filter_map, List.map_map]
  have hw : ∀ e ∈ (edgesOf S.graph.vertices (MCGap.table S.graph)).filter
      ((fun e => decide ((e.1 ∈ X) ≠ (e.2.1 ∈ X))) ∘
        (fun e : ℕ × ℕ => (e.1, e.2, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ)))),
      ((fun e => e.2.2) ∘ (fun e : ℕ × ℕ => (e.1, e.2, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ)))) e =
        1 / (Mv S.scale (MCGap.table S.graph) : ℚ) := fun _ _ => rfl
  rw [List.map_congr_left hw, List.map_const', List.sum_replicate, nsmul_eq_mul, ← List.countP_eq_length_filter]
  have hc := countP_edgesOf_table S.graph (fun u v => decide ((u ∈ X) ≠ (v ∈ X)))
  have hc' : (edgesOf S.graph.vertices (MCGap.table S.graph)).countP
      ((fun e => decide ((e.1 ∈ X) ≠ (e.2.1 ∈ X))) ∘
        (fun e : ℕ × ℕ => (e.1, e.2, 1 / (Mv S.scale (MCGap.table S.graph) : ℚ)))) =
      (edgesOf S.graph.vertices (MCGap.table S.graph)).countP (fun e => decide ((e.1 ∈ X) ≠ (e.2 ∈ X))) := rfl
  rw [hc', hc]
  unfold Graph.cutSize
  push_cast
  rw [mul_one_div]
  congr 1
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
  by_cases h1 : u < v <;> by_cases h2 : S.graph.adj u v = true <;>
    by_cases h3 : ((u : ℕ) ∈ X) <;> by_cases h4 : ((v : ℕ) ∈ X) <;> simp [h1, h2, h3, h4]

/-- **Maximum cut** of the normalised graph. -/
theorem normC_maxCut (S : ScaledGraph) :
    (normC S).maxCut = (S.graph.maxCut : ℝ) / (Mv S.scale (MCGap.table S.graph) : ℝ) := by
  have hM : (0 : ℝ) < Mv S.scale (MCGap.table S.graph) := by exact_mod_cast Mv_pos S
  unfold ReaderC.WGraph.maxCut
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨σ, hσ⟩ := Unweighted.graph_max_attained S.graph
    refine ⟨(Finset.range S.graph.vertices).filter
      (fun u => if h : u < S.graph.vertices then σ ⟨u, h⟩ = true else False), ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx; simp [normC]; omega
    · rw [cutWeight_normC]
      have : (fun u : Fin S.graph.vertices => decide ((u : ℕ) ∈ (Finset.range S.graph.vertices).filter
          (fun u => if h : u < S.graph.vertices then σ ⟨u, h⟩ = true else False))) = σ := by
        funext u; simp [u.isLt]
      rw [this, hσ]; push_cast; rfl
  · rintro x ⟨X, _, rfl⟩
    rw [cutWeight_normC]; push_cast
    apply div_le_div_of_nonneg_right _ hM.le
    exact_mod_cast cutSize_le_maxCut _ _

end MCB

#print axioms MCB.normC_dist
#print axioms MCB.normC_maxCut
