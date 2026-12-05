import Closure.MCDefs

/-!
# O155 `reading_maxcut_gap`: thm:gap's analytic core for EVERY rational t, from OpenAI's library (run 2026-12-05T0228Z)

OpenAI's frozen `OptimalMaxCut.main` fixes one `t` (the one beating `α_GW`). Its proof in OpenAI's library
(`Main.lean`, `Estimates/Sample.lean` `exists_grid_gap_parameters`) goes through for every rational `t ∈ (0,1)`:
soundness `exists_weighted_soundness t`, completeness `gridOutput_complete`, the UG reduction
`MaxCutGames.theorem11`, the printer `exists_encoded_gridComputer`. `gap_core` is that assembly with `t` given,
plus two facts the readers' total-weight-1 normalisation needs and the library does not state:

* `edge_bound` / `grid_edge_bound`: the printed simple graph has at most `scale · (1 + 2/K)` edges
  (`pairCutCount_discrepancy` with σ ≡ true, τ ≡ false, summed over the cluster pairs);
* `scale_le_sq`: `scale ≤ vertices²` (`vertices = N p⁶`, `N ≥ 1`, `scale = p¹²`).

Every lemma used is proved in the library (no frozen stub); the replay's axiom gate checks them.
-/

namespace OAI.MCGap

open OptimalMaxCut Finset

section Blowup

open OptimalMaxCut.Unweighted

variable {p : ℕ} [Fact p.Prime]

/-- Edges of the blow-up graph, cluster pair by cluster pair. -/
theorem blowup_edgeCount {N : ℕ} (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u) :
    edgeCount (blowupGraph (p := p) w hw) =
      ∑ u, ∑ v, if u < v then pairCutCount (p := p) (w u v) (fun _ => true) (fun _ => false) else 0 := by
  change (∑ u : Fin (N * p ^ 6), ∑ v : Fin (N * p ^ 6),
    if u < v ∧ (blowupGraph (p := p) w hw).adj u v = true then (1 : ℕ) else 0) = _
  rw [← Equiv.sum_comp (Unweighted.vertexEquiv N)]
  simp_rw [← Equiv.sum_comp (Unweighted.vertexEquiv N)]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases huv : u < v
  · simp only [huv, ite_true, pairCutCount]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp [blowup_adj, vertexEquiv_lt_of_lt u v x y huv, ne_of_lt huv]
  · simp only [huv, ite_false]
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    by_cases heq : u = v
    · subst v
      simp
    · have hn : ¬ Unweighted.vertexEquiv N (u, x) < Unweighted.vertexEquiv N (v, y) :=
        fun h => huv ((vertexEquiv_lt_iff_of_ne u v x y heq).mp h)
      simp [hn]

/-- The edge count of the blow-up graph against the total weight. -/
theorem blowup_edge_le {N : ℕ} (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u)
    (hbound : ∀ u v, u < v → 0 ≤ w u v ∧ w u v ≤ 1) :
    (edgeCount (blowupGraph (p := p) w hw) : ℝ) / (p : ℝ) ^ 12 ≤
      (totalWeight w : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [blowup_edgeCount]
  have htw : (totalWeight w : ℝ) = ∑ u, ∑ v, if u < v then (w u v : ℝ) else 0 := by
    simp only [totalWeight, Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero]
  rw [htw, ← twice_pair_count, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  push_cast
  rw [Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  by_cases huv : u < v
  · simp only [huv, ite_true]
    have h := pairCutCount_discrepancy (p := p) (w u v) (hbound u v huv).1 (hbound u v huv).2
      (fun _ => true) (fun _ => false)
    simp only [cutFraction_const, ite_true] at h
    have h2 := (abs_le.mp h).2
    simp only [Bool.false_eq_true, ite_false] at h2
    linarith
  · simp [huv]

end Blowup

/-- **Edge bound for OpenAI's deterministic output**: at most `scale · (1 + 2/K)` edges. -/
theorem edge_bound {N : ℕ} (K : ℕ) (hK : 0 < K) (w : Fin N → Fin N → ℚ) (hw : ∀ u v, w u v = w v u)
    (hnonneg : ∀ u v, u < v → 0 ≤ w u v) (hscale : Unweighted.totalWeight w ≤ 1) :
    (edgeCount (Unweighted.deterministicOutput K w hw).graph : ℝ) ≤
      (Unweighted.deterministicOutput K w hw).scale * (1 + 2 / (K : ℝ)) := by
  let p := Unweighted.searchPrime (K * (N + 1) ^ 2)
  have : Fact p.Prime := ⟨(Unweighted.searchPrime_spec _).1⟩
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Unweighted.searchPrime_spec (K * (N + 1) ^ 2)).1.pos
  have h := blowup_edge_le (p := p) w hw (Unweighted.normalized_pair_bound w hnonneg hscale)
  have he := Unweighted.selected_prime_error N K hK
  have hts : (Unweighted.totalWeight w : ℝ) ≤ 1 := by exact_mod_cast hscale
  have hp12 : 0 < (p : ℝ) ^ 12 := by positivity
  have key : (edgeCount (Unweighted.blowupGraph (p := p) w hw) : ℝ) ≤ (p : ℝ) ^ 12 * (1 + 2 / (K : ℝ)) := by
    have h3 := (div_le_iff₀ hp12).mp h
    have h4 : (Unweighted.totalWeight w : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) ≤
        1 + 2 / (K : ℝ) := by linarith
    calc _ ≤ _ := h3
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h4 hp12.le
  simpa only [Unweighted.deterministicOutput, Unweighted.blowupOutput, Nat.cast_pow] using key

open LongCode LongCode.InstanceAdapter MaxCutGames.Foundations.Target

/-- **Edge bound for the graph OpenAI's reduction prints.** -/
theorem grid_edge_bound {q : ℕ} (g : Instance q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1) (K : ℕ) :
    (edgeCount (gridGraph g t ht K).graph : ℝ) ≤ (gridGraph g t ht K).scale * (1 + 2 / ((K : ℝ) + 1)) := by
  have h := edge_bound (K + 1) (by omega)
    (Game.gridWeights (ofInstance g) t ht (vertexEquiv g.vertices q) (anchor g) K)
    (LongCode.aggregate_symm _) (fun u v _ => LongCode.aggregate_nonneg _ u v) (LongCode.aggregate_total _)
  simpa only [gridGraph, Game.gridOutput, Nat.cast_add, Nat.cast_one] using h

/-- **Scale at most vertices²** for every graph OpenAI's reduction prints. -/
theorem scale_le_sq {q : ℕ} (g : Instance q) (t : ℚ) (ht : t ∈ Set.Icc (-1 : ℚ) 1) (K : ℕ) :
    (gridGraph g t ht K).scale ≤ (gridGraph g t ht K).graph.vertices * (gridGraph g t ht K).graph.vertices := by
  have hN : 0 < g.vertices * 2 ^ q := Fin.pos (anchor g)
  simp only [gridGraph, Game.gridOutput, Unweighted.deterministicOutput, Unweighted.blowupOutput,
    Unweighted.blowupGraph]
  generalize Unweighted.searchPrime _ = p
  have h1 : p ^ 6 ≤ g.vertices * 2 ^ q * p ^ 6 := Nat.le_mul_of_pos_left _ hN
  calc p ^ 12 = p ^ 6 * p ^ 6 := by ring
    _ ≤ _ := Nat.mul_le_mul h1 h1

/-- The frozen language and the library's are the same predicate. -/
theorem binary3SAT_iff_language (w : List Bool) :
    OptimalMaxCut.binary3SAT w ↔ MaxCutGames.BinaryLanguage.language w := Iff.rfl

open MaxCutGames.Foundations.Complexity

/-- **thm:gap's core for every rational `t ∈ (0,1)` and every `ξ > 0`**, in OpenAI's own output form
(`maxCut / scale`), with the edge bound and `scale ≤ vertices²`. -/
theorem gap_core (t : ℚ) (ht0 : 0 < t) (ht1 : t < 1) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ (construct : List Bool → OptimalMaxCut.ScaledGraph)
      (pc : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) OptimalMaxCut.ScaledGraph.bits construct),
      (∀ k, Finite (pc.tm.Γ k)) ∧
      (∀ w, (construct w).scale ≤ (construct w).graph.vertices * (construct w).graph.vertices) ∧
      (∀ w, (edgeCount (construct w).graph : ℝ) ≤ (construct w).scale * (1 + ξ)) ∧
      (∀ w, MaxCutGames.BinaryLanguage.language w →
        (1 + (t : ℝ)) / 2 - ξ ≤ ((construct w).graph.maxCut : ℝ) / (construct w).scale) ∧
      (∀ w, ¬ MaxCutGames.BinaryLanguage.language w →
        ((construct w).graph.maxCut : ℝ) / (construct w).scale ≤
          (1 + 2 / Real.pi * Real.arcsin (t : ℝ)) / 2 + ξ) := by
  obtain ⟨δ0, hδ0, hsound⟩ := Game.exists_weighted_soundness t ht0 ht1 (ξ / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / ξ)
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have h6 : 6 < ξ * (K + 1) := by
    have := (div_lt_iff₀ hξ).mp hK
    nlinarith
  have hs3 : 3 / ((K : ℝ) + 1) ≤ ξ / 2 := by
    rw [div_le_iff₀ hK1]; nlinarith
  have hs2 : 2 / ((K : ℝ) + 1) ≤ ξ / 3 := by
    rw [div_le_iff₀ hK1]; nlinarith
  let εu : ℝ := min (ξ / 8) (1 / 4)
  have hεu : 0 < εu := lt_min (by linarith) (by norm_num)
  have hεu2 : εu < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hεu8 : εu ≤ ξ / 8 := min_le_left _ _
  let δ : ℝ := min δ0 (1 / 4)
  have hδ : 0 < δ := lt_min hδ0 (by norm_num)
  have hδ2 : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨ug⟩ := MaxCutGames.theorem11 εu δ hεu hεu2 hδ hδ2
  let ht : t ∈ Set.Icc (-1 : ℚ) 1 := ⟨by linarith, ht1.le⟩
  obtain ⟨pc, hpc⟩ := exists_encoded_gridComputer ug.alphabet t ht K
  refine ⟨fun input => gridGraph (ug.construct input) t ht K, MachineSequential.composeBits ug.computation pc,
    MachineFiniteAlphabet.composeBits ug.computation pc ug.finiteAlphabet hpc, ?_, ?_, ?_, ?_⟩
  · intro w; exact scale_le_sq _ t ht K
  · intro w
    have h := grid_edge_bound (ug.construct w) t ht K
    have hsc : (0 : ℝ) ≤ (gridGraph (ug.construct w) t ht K).scale := by positivity
    calc _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hsc
  · intro w hin
    obtain ⟨lx, ly, hsat⟩ := InstanceAdapter.complete _ _ (ug.completeness w hin)
    have hc := Game.gridOutput_complete (ofInstance (ug.construct w)) t ht
      (vertexEquiv (ug.construct w).vertices ug.alphabet) (anchor _) K lx ly
    change (1 + (t : ℝ)) / 2 - ξ ≤ ((gridGraph (ug.construct w) t ht K).graph.maxCut : ℝ) /
      (gridGraph (ug.construct w) t ht K).scale
    simp only [gridGraph]
    linarith
  · intro w hin
    have hs : (ofInstance (ug.construct w)).Sound δ :=
      InstanceAdapter.sound _ (ug.simpleBipartite w) _ (ug.soundness w hin)
    have hs' : (ofInstance (ug.construct w)).Sound δ0 := fun lx ly => (hs lx ly).trans (min_le_left _ _)
    have h := hsound (by have := ug.alphabetAtLeastTwo; omega) (ofInstance (ug.construct w))
      (vertexEquiv (ug.construct w).vertices ug.alphabet) hs'
    have he := Game.gridWeights_error (ofInstance (ug.construct w)) t ht
      (vertexEquiv (ug.construct w).vertices ug.alphabet) (anchor _) K
    have hg := abs_le.mp (Game.gridOutput_error (ofInstance (ug.construct w)) t ht
      (vertexEquiv (ug.construct w).vertices ug.alphabet) (anchor _) K)
    change ((gridGraph (ug.construct w) t ht K).graph.maxCut : ℝ) /
      (gridGraph (ug.construct w) t ht K).scale ≤ _
    simp only [gridGraph]
    linarith

end OAI.MCGap

#print axioms OAI.MCGap.edge_bound
#print axioms OAI.MCGap.grid_edge_bound
#print axioms OAI.MCGap.scale_le_sq
#print axioms OAI.MCGap.gap_core
