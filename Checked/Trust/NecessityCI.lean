import Checked.Trust.NonVacuity
import Checked.FSRev.RWallAssemble
import Checked.FSRev.RWallStartF
import Checked.FSRev.RWallStartP
import Checked.FalknerSkan.FSScale
import Checked.FalknerSkan.NegReversedWallShear

/-! Hypothesis necessity for `Checked.FalknerSkan.NegReversedWallShear.fs_neg_reversed_printed_overshoots`
(run 2026-12-02T1828Z): the zero stream function at the wall (hypothesis 4) and the zero velocity at the wall
(hypothesis 5) are NEEDED. The witnesses keep the printed wall shear and the pressure-gradient coefficient of the
statement and move one other wall value: the stream function to a hundredth of the scale factor (`RWallStartF`), or
the velocity to one hundredth (`RWallStartP`). Each start has a certified chain up to scaled time three that stays inside the
clamps with velocity below one and ends in the lower slow region, which no solution leaves
(`Checked.FSRev.RWallAssemble.wall_sol`): the velocity stays below one for ever, so it never overshoots. Module
`NecessityCI`. -/

namespace Checked.Trust.NecessityCI
open Set Filter Topology Checked.FSSep.SBase

theorem sqrtK_lo : (224280652008128304 / 100000000000000000 : ℝ) < Real.sqrt (2500 / 497) :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

theorem sqrtK_hi : Real.sqrt (2500 / 497 : ℝ) < 224280652008128305 / 100000000000000000 :=
  (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- The scaled printed wall shear lies in the start ball of both chains. -/
theorem alpha_ball :
    |(-0.005158 : ℝ) * Real.sqrt (2500 / 497) - (-11568396030579 / 1000000000000000)| ≤ 1 / 100000000000000 := by
  have h1 := sqrtK_lo
  have h2 := sqrtK_hi
  rw [abs_le]; constructor <;> nlinarith

/-- From a solution of the scaled problem with coefficient 2500/497 and p < 1 everywhere, the unscaled solution at
β = −1988/10000 with p < 1 everywhere, its wall values the scaled ones divided accordingly. -/
theorem unscale {F P Q : ℝ → ℝ}
    (tF : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt F (P η) (Ici 0) η)
    (tP : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt P (Q η) (Ici 0) η)
    (tQ : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt Q (-((2500 / 497 : ℝ) * F η * Q η) + 1 - P η ^ 2) (Ici 0) η)
    (hlt : ∀ η ∈ Ici (0 : ℝ), P η < 1) :
    ∃ f p q : ℝ → ℝ,
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt f (p η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt p (q η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt q (-(f η * q η) - (-1988 / 10000) * (1 - p η ^ 2)) (Ici 0) η) ∧
      f 0 = Real.sqrt (2500 / 497) * F 0 ∧ p 0 = P 0 ∧ q 0 = Q 0 / Real.sqrt (2500 / 497) ∧
      ∀ η ∈ Ici (0 : ℝ), p η < 1 := by
  have hc : 0 < Real.sqrt (2500 / 497 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hc2 : Real.sqrt (2500 / 497 : ℝ) ^ 2 = 2500 / 497 := Real.sq_sqrt (by norm_num)
  have tQ' : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt Q
      (-((2500 / 497 : ℝ) * F η * Q η) - (-1) * (1 - P η ^ 2)) (Ici 0) η :=
    fun η hη => (tQ η hη).congr_deriv (by ring)
  obtain ⟨A, B, C⟩ := Checked.FalknerSkan.FSScale.scale hc tF tP tQ'
  have hm := Checked.FalknerSkan.FSScale.mapsTo_div hc
  refine ⟨fun s => Real.sqrt (2500 / 497) * F (s / Real.sqrt (2500 / 497)),
    fun s => P (s / Real.sqrt (2500 / 497)), fun s => Q (s / Real.sqrt (2500 / 497)) / Real.sqrt (2500 / 497),
    A, B, fun s hs => ?_, by simp, by simp, by simp, fun s hs => hlt _ (hm hs)⟩
  refine (C s hs).congr_deriv ?_
  rw [hc2]; field_simp; ring

/-- β = −1988/10000, printed wall shear, stream function at the wall moved: a solution with p(0) = 0,
q(0) = −0.005158 and p < 1 on [0, ∞). -/
theorem printed_start_f :
    ∃ f p q : ℝ → ℝ,
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt f (p η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt p (q η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt q (-(f η * q η) - (-1988 / 10000) * (1 - p η ^ 2)) (Ici 0) η) ∧
      p 0 = 0 ∧ q 0 = -0.005158 ∧ ∀ η ∈ Ici (0 : ℝ), p η < 1 := by
  obtain ⟨F, P, Q, tF, tP, tQ, -, hP0, hQ0, hlt⟩ :=
    Checked.FSRev.RWallAssemble.wall_sol (K := 2500 / 497) (L := 3) (by norm_num) (by norm_num)
      ((1 / 100 : ℝ), (0 : ℝ), (-0.005158 : ℝ) * Real.sqrt (2500 / 497)) (by norm_num)
      (fun Y hY h0 => Checked.FSRev.RWallStartF.chainW hY h0 alpha_ball)
  obtain ⟨f, p, q, a1, a2, a3, -, a5, a6, a7⟩ := unscale tF tP tQ hlt
  have hc : 0 < Real.sqrt (2500 / 497 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨f, p, q, a1, a2, a3, by rw [a5, hP0], ?_, a7⟩
  rw [a6, hQ0]; field_simp

/-- β = −1988/10000, printed wall shear, velocity at the wall moved: a solution with f(0) = 0,
q(0) = −0.005158 and p < 1 on [0, ∞). -/
theorem printed_start_p :
    ∃ f p q : ℝ → ℝ,
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt f (p η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt p (q η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt q (-(f η * q η) - (-1988 / 10000) * (1 - p η ^ 2)) (Ici 0) η) ∧
      f 0 = 0 ∧ q 0 = -0.005158 ∧ ∀ η ∈ Ici (0 : ℝ), p η < 1 := by
  obtain ⟨F, P, Q, tF, tP, tQ, hF0, -, hQ0, hlt⟩ :=
    Checked.FSRev.RWallAssemble.wall_sol (K := 2500 / 497) (L := 3) (by norm_num) (by norm_num)
      ((0 : ℝ), (1 / 100 : ℝ), (-0.005158 : ℝ) * Real.sqrt (2500 / 497)) (by norm_num)
      (fun Y hY h0 => Checked.FSRev.RWallStartP.chainW hY h0 alpha_ball)
  obtain ⟨f, p, q, a1, a2, a3, a4, -, a6, a7⟩ := unscale tF tP tQ hlt
  have hc : 0 < Real.sqrt (2500 / 497 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨f, p, q, a1, a2, a3, by rw [a4, hF0]; simp, ?_, a7⟩
  rw [a6, hQ0]; field_simp

/-- The zero stream function at the wall is needed in `fs_neg_reversed_printed_overshoots`: with the stream function
at the wall moved and the printed wall shear kept, the velocity never exceeds one. -/
theorem fs_neg_reversed_printed_overshoots_h4 :
    necessity% Checked.FalknerSkan.NegReversedWallShear.fs_neg_reversed_printed_overshoots 4 := by
  obtain ⟨f, p, q, a1, a2, a3, a5, a6, a7⟩ := printed_start_f
  exact ⟨f, p, q, a1, a2, a3, a5, a6, fun ⟨η, hη, h⟩ => absurd (a7 η (le_of_lt hη)) (not_lt.2 h.le)⟩

/-- The zero velocity at the wall is needed in `fs_neg_reversed_printed_overshoots`: with the velocity at the wall
moved and the printed wall shear kept, the velocity never exceeds one. -/
theorem fs_neg_reversed_printed_overshoots_h5 :
    necessity% Checked.FalknerSkan.NegReversedWallShear.fs_neg_reversed_printed_overshoots 5 := by
  obtain ⟨f, p, q, a1, a2, a3, a4, a6, a7⟩ := printed_start_p
  exact ⟨f, p, q, a1, a2, a3, a4, a6, fun ⟨η, hη, h⟩ => absurd (a7 η (le_of_lt hη)) (not_lt.2 h.le)⟩

end Checked.Trust.NecessityCI
