import Checked.FSRev.RWallBase
import Checked.FSRev.RInv
import Checked.FSNeg.NUnclamp
import Checked.FalknerSkan.LimitCore

/-! Falkner–Skan adverse pressure gradient with a free scaled coefficient at least five, starts with a nonzero wall
value (run 2026-12-02T1828Z): a certified chain from a start (g₀, p₀, α) that stays inside the clamps with p < 1 and
ends in the lower slow region gives a solution of the unclamped problem on [0, ∞) with that start and p < 1
everywhere (the slow region is invariant, `Checked.FSRev.RInv.slow_inv_cl`). Module `RWallAssemble`. -/

namespace Checked.FSRev.RWallAssemble
open Set Filter Topology Checked.FSNeg.NBase Checked.FSSep.SBase Checked.FSRev.RWallBase
  Checked.FalknerSkan.LimitCore

/-- A chain from `y₀` inside the clamps with p < 1 on [0, L], ending in the lower slow region at L, gives a
solution of g''' + K g g'' − 1 + g'² = 0 on [0, ∞) from `y₀` with p < 1 everywhere. -/
theorem wall_sol {K : ℝ} (hK5 : 5 ≤ K) {L : ℝ} (hL : 0 ≤ L) (y₀ : ℝ × ℝ × ℝ) (hg0 : y₀.1 ≤ 1)
    (hC : ∀ Y : ℝ → ℝ × ℝ × ℝ, (∀ t ∈ Icc 0 L, HasDerivWithinAt Y (vS K t (Y t)) (Icc 0 L) t) → Y 0 = y₀ →
      (∀ t ∈ Icc 0 L, PhiW (fun t => (Y t).1) (fun t => (Y t).2.1) (fun t => (Y t).2.2) t) ∧
      (1 / 3 < (Y L).2.1 ∧ 0 < (Y L).2.2 ∧ (Y L).2.2 < 3 * (1 - (Y L).2.1) ∧ 11 / 15 < (Y L).1)) :
    ∃ F P Q : ℝ → ℝ,
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt F (P η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt P (Q η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt Q (-(K * F η * Q η) + 1 - P η ^ 2) (Ici 0) η) ∧
      F 0 = y₀.1 ∧ P 0 = y₀.2.1 ∧ Q 0 = y₀.2.2 ∧ ∀ η ∈ Ici (0 : ℝ), P η < 1 := by
  obtain ⟨Y, hY0, hYd⟩ := exists_solY K y₀
  set F := fun t => (Y t).1 with hFd
  set P := fun t => (Y t).2.1 with hPd
  set Q := fun t => (Y t).2.2 with hQd
  have hF : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt F (cl 2 (P η)) (Ici 0) η := fun η hη =>
    (hYd η hη).fst
  have hP : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt P (cl 2 (Q η)) (Ici 0) η := fun η hη =>
    (hYd η hη).snd.fst
  have hQ : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt Q
      (-(K * cl (max η 0 + 2) (F η) * cl 2 (Q η)) + 1 - cl 2 (P η) ^ 2) (Ici 0) η := fun η hη =>
    (hYd η hη).snd.snd
  obtain ⟨hPhi, e1, e2, e3, e4⟩ := hC Y (fun t ht => (hYd t ht.1).mono Icc_subset_Ici_self) hY0
  have hF0 : F 0 = y₀.1 := by simp [hFd, hY0]
  -- f(L) ≤ L + 1: t − f t is nondecreasing on [0, L] (f' = cl 2 p ≤ 1 there)
  have hgm : MonotoneOn (fun s => s - F s) (Icc 0 L) :=
    mono (g' := fun s => 1 - cl 2 (P s))
      (fun x hx => ((hasDerivWithinAt_id x (Ici 0)).sub (hF x hx))) le_rfl (fun x hx => by
        have := (hPhi x ⟨hx.1.le, hx.2.le⟩).2
        have : cl 2 (P x) ≤ 1 := by
          unfold cl; exact max_le (by norm_num) ((min_le_right _ _).trans this.le)
        linarith)
  have hfL : F L ≤ L + 1 := by
    have := hgm ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
    simp only [hF0] at this; linarith
  have I := Checked.FSRev.RInv.slow_inv_cl hK5 hF hP hQ hL e1 (hPhi L ⟨hL, le_rfl⟩).2 e2 e3 e4 hfL
  have box : ∀ η ∈ Ici (0 : ℝ), |F η| ≤ η + 2 ∧ |P η| ≤ 2 ∧ |Q η| ≤ 2 := by
    intro η hη
    have hη0 : (0 : ℝ) ≤ η := hη
    rcases le_total η L with h | h
    · exact (hPhi η ⟨hη0, h⟩).1
    · obtain ⟨u1, u2, u3, u4, u5, u6⟩ := I η h
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩⟩
  have ceq : ∀ {c y : ℝ}, |y| ≤ c → cl c y = y := fun h => cl_of_abs_le h
  have tF : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt F (P η) (Ici 0) η := fun η hη => by
    have := hF η hη; rwa [ceq (box η hη).2.1] at this
  have tP : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt P (Q η) (Ici 0) η := fun η hη => by
    have := hP η hη; rwa [ceq (box η hη).2.2] at this
  have tQ : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt Q (-(K * F η * Q η) + 1 - P η ^ 2) (Ici 0) η :=
    fun η hη => by
    have hη0 : (0 : ℝ) ≤ η := hη
    have := hQ η hη
    rwa [ceq (c := max η 0 + 2) (y := F η) (by rw [max_eq_left hη0]; exact (box η hη).1),
      ceq (box η hη).2.2, ceq (box η hη).2.1] at this
  refine ⟨F, P, Q, tF, tP, tQ, hF0, by simp [hPd, hY0], by simp [hQd, hY0], fun η hη => ?_⟩
  rcases le_total η L with h | h
  · exact (hPhi η ⟨hη, h⟩).2
  · exact (I η h).2.1

end Checked.FSRev.RWallAssemble
