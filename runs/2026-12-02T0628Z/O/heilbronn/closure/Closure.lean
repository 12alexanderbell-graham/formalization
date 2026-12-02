import Readings.heilbronn
import ComparatorChallenges.HeilbronnTriangle

/-! # Target O, family O94 (scope document 191): what the frozen statements give the readers of the Heilbronn
paper (run 2026-12-02T0628Z).

The frozen statements are weaker than Theorem 1.1, as scope document 191 discloses: `heilbronn_power_lower_bound`
gives point sets of area at least `n^{-2+η}` along an unbounded sequence of sizes, not for every large `n`, with the
explicit `η = 1/(100000 K)`; `almost_n_minus_two_refuted` refutes the almost-`n^{-2}` bound at `ε = η/2`. So:

* **Closed:** reader A's "the almost `n^{-2}` formulation is false" (`almost_false_A`): reader A's `Δ(n)` (an `sSup`
  over point sets) bounds every point set's minimum triangle, so reader A's bound at `ε` gives the frozen
  `eventualAlmostUpperBound ε` (with the constant raised to `max C 1 > 0`). Reader A's literal theorem
  `reading_almost_formulation` (the formulation the paper disproves, written by the reader as a claim) is refuted
  (`almost_formulation_refuted_A`).
* **Closed by the deduction alone (no frozen statement needed):** readers B and C's "in particular" (`Δ(n) ≥
  n^{-2+η/2}` eventually, from Theorem 1.1's conclusion as hypothesis) and reader C's "the formulation fails at
  `η/2`" (conditional on Theorem 1.1's conclusion): `c₁ n^{η/2} → ∞`.
* **Not closed (disclosed gap):** every reader's Theorem 1.1 (all `n ≥ n₀`); reader A's and B's statements that
  bundle Theorem 1.1; reader B's refutation (its `Δ(n)` is a relation, so the refutation needs the maximum to exist,
  a compactness fact not proved here); reader A's existence of the maximum. -/

open OAI.Problem355 Filter

namespace TargetO.Heilbronn

theorem abs_det_le {p q r : ℝ × ℝ} (hp : p ∈ ReaderA.unitSquare) (hq : q ∈ ReaderA.unitSquare)
    (hr : r ∈ ReaderA.unitSquare) :
    |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)| ≤ 2 := by
  obtain ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩⟩ := hp
  obtain ⟨⟨hq1, hq1'⟩, ⟨hq2, hq2'⟩⟩ := hq
  obtain ⟨⟨hr1, hr1'⟩, ⟨hr2, hr2'⟩⟩ := hr
  have h1 : |q.1 - p.1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |r.2 - p.2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |q.2 - p.2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : |r.1 - p.1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)|
      ≤ |(q.1 - p.1) * (r.2 - p.2)| + |(q.2 - p.2) * (r.1 - p.1)| := abs_sub _ _
    _ = |q.1 - p.1| * |r.2 - p.2| + |q.2 - p.2| * |r.1 - p.1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * 1 + 1 * 1 := by gcongr
    _ = 2 := by norm_num

theorem bdd_A (n : ℕ) : BddAbove (ReaderA.deltaValues n) := by
  refine ⟨1, ?_⟩
  rintro d ⟨P, h, hsq, -, rfl⟩
  obtain ⟨t, ht⟩ := ReaderA.distinctTriples_nonempty h
  have hmem := (Finset.mem_filter.1 ht).1
  simp only [Finset.mem_product] at hmem
  refine (Finset.inf'_le _ ht).trans ?_
  simp only [ReaderA.area]
  have := abs_det_le (hsq hmem.1) (hsq hmem.2.1) (hsq hmem.2.2)
  linarith

theorem frozen_of_A (ε : ℝ) (h : ReaderA.AlmostBoundAt ε) : eventualAlmostUpperBound ε := by
  obtain ⟨C, n₀, hC⟩ := h
  refine ⟨max C 1, by positivity, n₀, fun n hn h3 P hP hsq => ?_⟩
  have hc : 3 ≤ P.card := hP ▸ h3
  have hsq' : (↑P : Set (ℝ × ℝ)) ⊆ ReaderA.unitSquare := fun p hp => by
    obtain ⟨a, b, c, d⟩ := hsq p hp
    exact ⟨⟨a, b⟩, ⟨c, d⟩⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf' (ReaderA.distinctTriples_nonempty hc)
    (fun t => ReaderA.area t.1 t.2.1 t.2.2)
  have hle : ReaderA.DeltaP P hc ≤ ReaderA.Delta n := le_csSup (bdd_A n) ⟨P, hc, hsq', hP, rfl⟩
  have hD := hC n h3 hn
  have hmem := Finset.mem_filter.1 ht
  simp only [Finset.mem_product] at hmem
  have hpos : 0 ≤ (n : ℝ) ^ (-2 + ε) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  unfold hasTriangleAreaAtMost
  refine ⟨t.1, hmem.1.1, t.2.1, hmem.1.2.1, t.2.2, hmem.1.2.2, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
  have harea : triangleArea t.1 t.2.1 t.2.2 = ReaderA.area t.1 t.2.1 t.2.2 := by
    simp only [triangleArea, ReaderA.area]; ring
  have hmin' : ReaderA.DeltaP P hc = ReaderA.area t.1 t.2.1 t.2.2 := hmin
  rw [harea, ← hmin']
  calc ReaderA.DeltaP P hc ≤ ReaderA.Delta n := hle
    _ ≤ C * (n : ℝ) ^ (-2 + ε) := hD
    _ ≤ max C 1 * (n : ℝ) ^ (-2 + ε) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos

theorem almost_false_A (hF : type_of% @almost_n_minus_two_refuted) :
    type_of% @ReaderA.reading_almost_formulation_false := by
  intro hA
  exact hF.2 (frozen_of_A _ (hA _ hF.1))

theorem almost_formulation_refuted_A (hF : type_of% @almost_n_minus_two_refuted) :
    ¬ (type_of% @ReaderA.reading_almost_formulation) :=
  almost_false_A hF

/-! ## The "in particular" deduction -/

theorem eventually_big (η c₁ C : ℝ) (hη : 0 < η) (hc : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, C < c₁ * (n : ℝ) ^ (η / 2) := by
  have : Tendsto (fun n : ℕ => c₁ * (n : ℝ) ^ (η / 2)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  exact this.eventually_gt_atTop C

theorem split (n : ℕ) (hn : 1 ≤ n) (η : ℝ) :
    (n : ℝ) ^ (-2 + η) = (n : ℝ) ^ (-2 + η / 2) * (n : ℝ) ^ (η / 2) := by
  rw [← Real.rpow_add (by exact_mod_cast hn)]
  ring_nf

theorem in_particular_core (η c₁ : ℝ) (hη : 0 < η) (hc : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-2 + η / 2) ≤ c₁ * (n : ℝ) ^ (-2 + η) := by
  filter_upwards [eventually_big η c₁ 1 hη hc, eventually_ge_atTop 1] with n hn h1
  rw [split n h1 η, mul_comm ((n : ℝ) ^ (-2 + η / 2)), ← mul_assoc]
  have hpos : 0 ≤ (n : ℝ) ^ (-2 + η / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  nlinarith

theorem closure_C_in_particular : type_of% @ReaderC.reading_heilbronn_in_particular := by
  rintro η c₁ hη hc ⟨n₀, h3, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (in_particular_core η c₁ hη hc)
  exact ⟨max N n₀, le_trans h3 (le_max_right _ _), fun n hn =>
    (hN n (le_trans (le_max_left _ _) hn)).trans (h n (le_trans (le_max_right _ _) hn))⟩

theorem closure_B_in_particular : type_of% @ReaderB.reading_in_particular := by
  intro η c₁ hη hc n₀ h3 h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (in_particular_core η c₁ hη hc)
  exact ⟨max N n₀, fun n hn d hd =>
    (hN n (le_trans (le_max_left _ _) hn)).trans (h n (le_trans (le_max_right _ _) hn) d hd)⟩

theorem closure_C_almost_fails : type_of% @ReaderC.reading_heilbronn_almost_fails := by
  rintro η c₁ hη hc ⟨n₀, h3, h⟩ ⟨C, n₁, -, hC⟩
  obtain ⟨n, hn⟩ := (eventually_atTop.1 ((eventually_big η c₁ C hη hc).and
    ((eventually_ge_atTop (max n₀ n₁)).and (eventually_ge_atTop 1)))).imp fun N hN => hN N le_rfl
  obtain ⟨hbig, hmax, h1⟩ := hn
  have hlo := h n (le_trans (le_max_left _ _) hmax)
  have hhi := hC n (le_trans (le_max_right _ _) hmax)
  rw [split n h1 η] at hlo
  have hpos : 0 < (n : ℝ) ^ (-2 + η / 2) := Real.rpow_pos_of_pos (by exact_mod_cast h1) _
  have : c₁ * (n : ℝ) ^ (η / 2) ≤ C := by
    have := hlo.trans hhi
    nlinarith
  linarith

end TargetO.Heilbronn

#print axioms TargetO.Heilbronn.almost_false_A
#print axioms TargetO.Heilbronn.almost_formulation_refuted_A
#print axioms TargetO.Heilbronn.closure_B_in_particular
#print axioms TargetO.Heilbronn.closure_C_in_particular
#print axioms TargetO.Heilbronn.closure_C_almost_fails
