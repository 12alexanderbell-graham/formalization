import Mathlib
import Readings.Doubling
import ComparatorChallenges.DoublingHilbert
import Closure.Doubling

/-! # Target O, family O27: reader B's Hilbert reading (closed balls, exactly 76800), closed from the frozen
`DoublingHilbert.main` (run 2026-12-18T0027Z)

Runs 2026-11-27T0628Z and 2026-12-17T2227Z left reader B's Hilbert reading open: B reads "every ball" as closed
balls, the frozen statement has open balls, and `closed_of_open` only gives the constant squared. This file closes
B's reading with the same constant 76800, by changing the witness set: if `S` is open-ball doubling with at most
`Λ` centres in `S`, its closure in a complete metric space is closed-ball doubling with at most `Λ` centres in the
closure, and a bi-Lipschitz map on the closure restricts to one on `S`.

General tool (`closure_closedDoubling`): any complete metric space, any `S`, any `Λ`. Proof: balls of `S` are
totally bounded (iterate the doubling), so closed balls of the closure are compact (completeness); for each `n`
the closed ball of radius `r` of the closure is covered by `Λ` closed balls of radius `r/2 + δₙ` with centres in a
fixed compact set (`approx_cover`); a convergent subsequence of the centre tuples gives `Λ` centres with radius
exactly `r/2` (a point outside every limit ball is eventually outside every approximate ball, `Fin Λ` finite). -/

namespace TargetO.DoublingB2

open Metric Filter Topology

variable {X : Type*} [MetricSpace X]

/-- The frozen shape of open-ball doubling: at most `Λ` centres, in `S`. -/
def OpenDoubling (S : Set X) (Λ : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r → ∃ centers : Finset S, centers.card ≤ Λ ∧
    ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

/-- Iterated doubling: every open ball of `S` of radius `R` is covered by finitely many balls of radius `R / 2 ^ m`
centred in `S`. -/
theorem cover_iter {S : Set X} {Λ : ℕ} (hd : OpenDoubling S Λ) :
    ∀ m : ℕ, ∀ (x : S) (R : ℝ), 0 < R → ∃ t : Finset S, ∀ y : S, dist y x < R → ∃ c ∈ t, dist y c < R / 2 ^ m := by
  classical
  intro m
  induction m with
  | zero => exact fun x R _ => ⟨{x}, fun y hy => ⟨x, Finset.mem_singleton_self x, by simpa using hy⟩⟩
  | succ m ih =>
    intro x R hR
    obtain ⟨t, ht⟩ := ih x R hR
    have hpos : (0 : ℝ) < R / 2 ^ m := by positivity
    choose! t₂ _ ht₂ using fun c : S => hd c (R / 2 ^ m) hpos
    refine ⟨t.biUnion t₂, fun y hy => ?_⟩
    obtain ⟨c, hc, hyc⟩ := ht y hy
    obtain ⟨c', hc', hyc'⟩ := ht₂ c y hyc
    refine ⟨c', Finset.mem_biUnion.2 ⟨c, hc, hc'⟩, ?_⟩
    rw [pow_succ, ← div_div]; exact hyc'

/-- Open balls of `S`, seen in `X`, are totally bounded. -/
theorem totallyBounded_ball {S : Set X} {Λ : ℕ} (hd : OpenDoubling S Λ) (z : S) (R : ℝ) (hR : 0 < R) :
    TotallyBounded ((↑) '' {y : S | dist y z < R} : Set X) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hR) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨t, ht⟩ := cover_iter hd m z R hR
  refine ⟨(t.image ((↑) : S → X) : Set X), Finset.finite_toSet _, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc, hyc⟩ := ht y hy
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)) ?_
  rw [mem_ball]
  have h2 : R / 2 ^ m < ε := by
    rw [div_pow, one_pow, lt_div_iff₀ hR] at hm
    rw [div_lt_iff₀ (by positivity)]
    calc R = R * 2 ^ m * (1 / 2 ^ m) := by field_simp
      _ < ε * 2 ^ m := by nlinarith [show (0:ℝ) < 2 ^ m from by positivity]
  exact lt_trans hyc h2

/-- Closed balls of radius `2 r` of the closure, intersected with it, are compact. -/
theorem isCompact_closure_ball [CompleteSpace X] {S : Set X} {Λ : ℕ} (hd : OpenDoubling S Λ) (x : X)
    (hx : x ∈ closure S) (r : ℝ) (hr : 0 < r) : IsCompact (closedBall x (2 * r) ∩ closure S) := by
  obtain ⟨z, hzS, hzx⟩ := Metric.mem_closure_iff.1 hx r hr
  have hTB := (totallyBounded_ball hd ⟨z, hzS⟩ (4 * r) (by linarith)).closure
  refine isCompact_iff_totallyBounded_isComplete.2
    ⟨hTB.subset ?_, (isClosed_closedBall.inter isClosed_closure).isComplete⟩
  rintro p ⟨hp, hpS⟩
  rw [Metric.mem_closure_iff] at hpS ⊢
  intro ε hε
  obtain ⟨s, hs, hps⟩ := hpS (min ε r) (lt_min hε hr)
  refine ⟨s, ⟨⟨s, hs⟩, ?_, rfl⟩, lt_of_lt_of_le hps (min_le_left _ _)⟩
  show dist s z < 4 * r
  have h1 : dist p x ≤ 2 * r := hp
  have h2 : dist p s < r := lt_of_lt_of_le hps (min_le_right _ _)
  calc dist s z ≤ dist s p + dist p x + dist x z := dist_triangle4 s p x z
    _ < r + 2 * r + r := by rw [dist_comm s p]; linarith
    _ = 4 * r := by ring

/-- For each `δ ∈ (0, r/2]`, `Λ` centres in the compact set above cover the closed ball of radius `r` of the closure
with radius `r/2 + δ`. -/
theorem approx_cover {S : Set X} {Λ : ℕ} (hd : OpenDoubling S Λ) (x : X) (hx : x ∈ closure S) (r δ : ℝ)
    (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 2) :
    ∃ g : Fin Λ → X, (∀ i, g i ∈ closedBall x (2 * r) ∩ closure S) ∧
      ∀ y ∈ closure S, dist y x ≤ r → ∃ i, dist y (g i) ≤ r / 2 + δ := by
  classical
  obtain ⟨z, hzS, hzx⟩ := Metric.mem_closure_iff.1 hx (δ / 2) (by linarith)
  obtain ⟨t, ht, hcov⟩ := hd ⟨z, hzS⟩ (r + δ) (by linarith)
  let f : Fin t.card → X := fun j =>
    if dist ((t.equivFin.symm j : S) : X) x ≤ 2 * r then ((t.equivFin.symm j : S) : X) else x
  let e : Fin t.card → Fin Λ := Fin.castLE ht
  have he : Function.Injective e := Fin.castLE_injective ht
  refine ⟨Function.extend e f (fun _ => x), ?_, ?_⟩
  · have hxK : x ∈ closedBall x (2 * r) ∩ closure S := ⟨by simp [mem_closedBall]; linarith, hx⟩
    intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      simp only [f]
      split_ifs with h
      · exact ⟨h, subset_closure (t.equivFin.symm j : S).2⟩
      · exact hxK
    · rw [Function.extend_apply' _ _ _ hi]; exact hxK
  · intro y hy hyx
    obtain ⟨s, hs, hys⟩ := Metric.mem_closure_iff.1 hy (δ / 2) (by linarith)
    have hsz : dist (⟨s, hs⟩ : S) ⟨z, hzS⟩ < r + δ := by
      show dist s z < r + δ
      calc dist s z ≤ dist s y + dist y x + dist x z := dist_triangle4 s y x z
        _ < δ / 2 + r + δ / 2 := by rw [dist_comm s y]; linarith
        _ = r + δ := by ring
    obtain ⟨c, hc, hsc⟩ := hcov ⟨s, hs⟩ hsz
    have hsc' : dist s (c : X) < (r + δ) / 2 := hsc
    have hyc : dist y (c : X) ≤ r / 2 + δ := by
      have := dist_triangle y s (c : X)
      linarith
    have hcx : dist (c : X) x ≤ 2 * r := by
      have := dist_triangle (c : X) y x
      rw [dist_comm (c : X) y] at this
      linarith
    let j : Fin t.card := t.equivFin ⟨c, hc⟩
    refine ⟨e j, ?_⟩
    rw [he.extend_apply]
    have hj : (t.equivFin.symm j : S) = c := by simp [j]
    simp only [f, hj, if_pos hcx]
    exact hyc

/-- **General tool.** In a complete metric space, the closure of an open-ball doubling set (at most `Λ` centres in
the set) is closed-ball doubling with at most `Λ` closed balls of half the radius centred in the closure. -/
theorem closure_closedDoubling [CompleteSpace X] {S : Set X} {Λ : ℕ} (hd : OpenDoubling S Λ) :
    ∀ (x : closure S) (r : ℝ), 0 < r → ∃ t : Finset (closure S), t.card ≤ Λ ∧
      closedBall x r ⊆ ⋃ c ∈ t, closedBall c (r / 2) := by
  classical
  intro x r hr
  set K := closedBall (x : X) (2 * r) ∩ closure S with hKdef
  have hK : IsCompact K := isCompact_closure_ball hd x x.2 r hr
  let δ : ℕ → ℝ := fun n => r / 2 * (1 / ((n : ℝ) + 1))
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  have hδle : ∀ n, δ n ≤ r / 2 := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    calc δ n ≤ r / 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = r / 2 := mul_one _
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (r / 2)
    rw [mul_zero] at h
    exact h
  choose g hgK hgcov using fun n => approx_cover hd x x.2 r (δ n) hr (hδpos n) (hδle n)
  have hpi : IsCompact (Set.pi Set.univ fun _ : Fin Λ => K) := isCompact_univ_pi fun _ => hK
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hpi.tendsto_subseq (x := g) fun n => Set.mem_univ_pi.2 (hgK n)
  have haK : ∀ i, a i ∈ K := Set.mem_univ_pi.1 ha
  refine ⟨Finset.univ.image fun i => (⟨a i, (haK i).2⟩ : closure S), ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro y hy
    have hyx : dist (y : X) x ≤ r := hy
    have : ∃ i, dist (y : X) (a i) ≤ r / 2 := by
      by_contra hno
      push_neg at hno
      have hev : ∀ᶠ n in atTop, ∀ i, r / 2 < dist (y : X) (g (φ n) i) - δ (φ n) := by
        rw [Filter.eventually_all]
        intro i
        have h1 : Tendsto (fun n => g (φ n) i) atTop (𝓝 (a i)) := tendsto_pi_nhds.1 hlim i
        have h2 : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := hδlim.comp hφ.tendsto_atTop
        have h3 := ((tendsto_const_nhds (x := (y : X))).dist h1).sub h2
        rw [sub_zero] at h3
        exact h3.eventually_const_lt (hno i)
      obtain ⟨n, hn⟩ := hev.exists
      obtain ⟨i, hi⟩ := hgcov (φ n) y y.2 hyx
      linarith [hn i]
    obtain ⟨i, hi⟩ := this
    exact Set.mem_biUnion (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (mem_closedBall.2 hi)

/-- Reader B's Hilbert reading (closed balls, constant exactly 76800), from the frozen `DoublingHilbert.main`:
the witness is the closure of OpenAI's set. -/
theorem B_thm : (type_of% @OAI.DoublingHilbert.main) → (type_of% @ReaderB.readingMain) := by
  rintro ⟨S, hd, hn⟩
  have hd' : OpenDoubling S 76800 := hd
  refine ⟨closure S, ?_, ?_⟩
  · intro x r hr
    exact closure_closedDoubling hd' x r hr
  · intro k hk D f
    apply TargetO.Doubling.no_embed _ D f
    rintro ⟨f, a, ha, D, hD, hf⟩
    apply hn k hk
    refine ⟨fun s => f (Set.inclusion subset_closure s), a, ha, D, hD, fun x y => ?_⟩
    have e : dist (Set.inclusion subset_closure x : closure S) (Set.inclusion subset_closure y) = dist x y := by
      simp only [Subtype.dist_eq, Set.coe_inclusion]
    rw [← e]
    exact hf _ _

end TargetO.DoublingB2

#print axioms TargetO.DoublingB2.closure_closedDoubling
#print axioms TargetO.DoublingB2.B_thm
