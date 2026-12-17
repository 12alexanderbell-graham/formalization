import Mathlib
import Readings.Doubling
import ComparatorChallenges.CompactBanach
import Closure.Doubling

/-! # Target O, family O27: reader B's compact Banach reading, closed from the frozen `CompactBanach.main`
(run 2026-12-17T2227Z)

Run 2026-11-27T0628Z left both of reader B's readings open: B reads "balls" as closed balls, and closed-ball
doubling with the fixed constant 76800 does not follow from the frozen open-ball statement. In the compact Banach
theorem the constant is existential (`∃ Λ`), so B's closed-ball form follows with `Λ * Λ`: the closed ball of
radius `r` lies in the open ball of radius `2r`, covered by `Λ` open balls of radius `r` centred in `K`, each
covered by `Λ` open balls of radius `r/2` centred in `K` (`closed_of_open`). The embedding half is run
0628Z's `no_embed`. Reader B's Hilbert reading (closed balls, exactly 76800) stays open. -/

namespace TargetO.DoublingB

open Metric

/-- Open-ball doubling with at most `Λ` centres gives closed-ball doubling with at most `Λ * Λ` centres. -/
theorem closed_of_open {X : Type*} [MetricSpace X] {Λ : ℕ}
    (h : ∀ x : X, ∀ r : ℝ, 0 < r → ∃ centers : Finset X, centers.card ≤ Λ ∧
      ∀ y : X, dist y x < r → ∃ c ∈ centers, dist y c < r / 2)
    (x : X) (r : ℝ) (hr : 0 < r) : ∃ t : Finset X, t.card ≤ Λ * Λ ∧
      closedBall x r ⊆ ⋃ c ∈ t, closedBall c (r / 2) := by
  classical
  obtain ⟨t₁, ht₁, hc₁⟩ := h x (2 * r) (by linarith)
  choose! t₂ ht₂ hc₂ using fun c => h c r hr
  refine ⟨t₁.biUnion t₂, ?_, ?_⟩
  · calc (t₁.biUnion t₂).card ≤ ∑ c ∈ t₁, (t₂ c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ t₁, Λ := Finset.sum_le_sum fun c _ => ht₂ c
      _ = t₁.card * Λ := by simp
      _ ≤ Λ * Λ := Nat.mul_le_mul_right _ ht₁
  · intro y hy
    have hy' : dist y x < 2 * r := lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)
    obtain ⟨c, hc, hyc⟩ := hc₁ y hy'
    have hyc2 : dist y c < r := by linarith
    obtain ⟨c', hc', hyc'⟩ := hc₂ c y hyc2
    exact Set.mem_biUnion (Finset.mem_biUnion.2 ⟨c, hc, hc'⟩) (mem_closedBall.2 hyc'.le)

theorem B_banach : (type_of% @OAI.CompactBanach.main.{0, 0}) → (type_of% @ReaderB.readingBanach) := by
  rintro ⟨Λ, h⟩
  refine ⟨Λ * Λ, fun E _ _ _ hE => ?_⟩
  obtain ⟨K, hK, hd, hn⟩ := h E hE
  refine ⟨K, hK, fun x r hr => closed_of_open (fun x r hr => ?_) x r hr, fun F _ _ hF D f => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := hd x r hr
    exact ⟨c, hc1, fun y hy => by simpa using hc2 y hy⟩
  · exact TargetO.Doubling.no_embed (hn F) D f

/-- Reader B's Hilbert reading with the constant squared (`76800 * 76800`): what the frozen open-ball statement gives
for B's closed balls. B's reading itself (exactly 76800 for closed balls) is not closed: the paper says "every ball"
without open or closed (`runs/2026-11-27T0628Z/O/doubling/sources/main_lines31-53.tex`), scope document 098 is silent,
and the frozen statement fixes open balls. -/
theorem B_thm_sq : (type_of% @OAI.DoublingHilbert.main) →
    ∃ S : Set ReaderB.L2, ReaderB.DoublingAtMost S (76800 * 76800) ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (D : ℝ) (f : S → EuclideanSpace ℝ (Fin k)), ¬ ReaderB.IsBiLipEmbedding f D := by
  rintro ⟨S, hd, hn⟩
  exact ⟨S, fun x r hr => closed_of_open hd x r hr, fun k hk D f => TargetO.Doubling.no_embed (hn k hk) D f⟩

end TargetO.DoublingB

#print axioms TargetO.DoublingB.B_banach
#print axioms TargetO.DoublingB.B_thm_sq
