import Checked.Trust.NonVacuity
import Checked.FSRev.RUpTen
import Checked.FSRev.RUpInv
import Checked.FSRev.RGlobal
import Checked.FSAtt.AFlow
import Checked.FalknerSkan.FSScale
import Checked.FalknerSkan.NegTenth
import Checked.FalknerSkan.NegWindow
import Checked.FalknerSkan.NegDecay

/-! Hypothesis necessity (run 2026-12-02T1828Z): the positive shear is NEEDED in
`Checked.FalknerSkan.NegWindow.fs_neg_tenth_monotone_lt` (hypothesis 7) and in
`Checked.FalknerSkan.NegDecay.fs_neg_decay_max_shear` (hypothesis 16, the shear of the second solution). The witness,
at the pressure-gradient coefficient minus one tenth: zero stream function and velocity at the wall and a wall shear
above the window of the monotone solution; the velocity overshoots the edge value and returns to it from above. A
certified chain (`Checked.FSRev.RUpTen`) carries the solution strictly inside the clamps into the upper slow region,
the dissipative tail field continues it for ever (`Checked.FSRev.RGlobal.tail`), the region is invariant and the
velocity tends to the edge value from above (`Checked.FSRev.RUpInv`). Module `NecessityCJ`. -/

namespace Checked.Trust.NecessityCJ
open Set Filter Topology Checked.FSNeg.NBase Checked.FSSep.SBase Checked.FSRev.RIdent Checked.FSRev.RGlobal

/-- The glued scaled solution at coefficient ten: the clamped flow on [0, 2], the tail flow after. -/
theorem up_scaled : ∃ G : ℝ → ℝ × ℝ × ℝ, G 0 = (0, 0, 21 / 20) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt G (uS 10 (G t)) (Ici 0) t) ∧
    1 < (G 2).2.1 ∧ (G 2).2.1 < 5 / 4 ∧ (G 2).2.2 < 0 ∧ -((G 2).2.1 - 1) / 2 < (G 2).2.2 ∧ 1 / 2 < (G 2).1 := by
  set Y := Checked.FSAtt.AFlow.flowA 10 (21 / 20) with hYd
  have hY : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt Y (vS 10 t (Y t)) (Icc 0 2) t :=
    fun t ht => (Checked.FSAtt.AFlow.flowA_deriv _ _ t ht.1).mono Icc_subset_Ici_self
  have hY0 : Y 0 = (0, 0, 21 / 20) := Checked.FSAtt.AFlow.flowA_zero _ _
  obtain ⟨hbox, e1, e2, e3, e4, e5, e6⟩ := Checked.FSRev.RUpTen.chainU hY hY0
  have hYu : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt Y (uS 10 (Y t)) (Icc 0 2) t := by
    intro t ht
    obtain ⟨b1, b2, b3⟩ := hbox t ht
    rw [← vS_eq ht.1 b1.le b2.le b3.le]
    exact hY t ht
  set Tf := flowT 10 (Y 2) with hTd
  have hT0 : Tf 0 = Y 2 := flowT_zero _ _
  have hTu := tail (K := 10) (by norm_num) (flowT_deriv 10 (Y 2))
    (by rw [← hTd, hT0]; linarith) (by rw [← hTd, hT0]; exact e6)
    (by rw [← hTd, hT0]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    (by rw [← hTd, hT0]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  set G : ℝ → ℝ × ℝ × ℝ := fun t => if t ≤ 2 then Y t else Tf (t - 2) with hGd
  have hGY : EqOn G Y (Icc 0 2) := fun t ht => by simp only [hGd, if_pos ht.2]
  have hGT : EqOn G (fun t => Tf (t - 2)) (Ici 2) := by
    intro t ht
    rcases eq_or_lt_of_le (show (2 : ℝ) ≤ t from ht) with h | h
    · subst h; simp only [hGd, le_refl, if_true, sub_self, hT0]
    · simp only [hGd, if_neg (not_le.2 h)]
  have hA : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt G (uS 10 (G t)) (Icc 0 2) t := by
    intro t ht
    rw [hGY ht]
    exact (hYu t ht).congr hGY (hGY ht)
  have hB : ∀ t ∈ Ici (2 : ℝ), HasDerivWithinAt G (uS 10 (G t)) (Ici 2) t := by
    intro t ht
    have hm : MapsTo (fun t : ℝ => t - 2) (Ici 2) (Ici 0) := fun x hx => by
      simp only [mem_Ici] at hx ⊢; linarith
    have ht' : t - 2 ∈ Ici (0 : ℝ) := hm ht
    have h1 := (hTu (t - 2) ht').scomp t ((hasDerivWithinAt_id t (Ici 2)).sub_const 2) hm
    rw [one_smul] at h1
    rw [hGT ht]
    exact h1.congr hGT (hGT ht)
  have hG2 : G 2 = Y 2 := hGY ⟨by norm_num, le_rfl⟩
  refine ⟨G, by simp only [hGd]; norm_num [hY0], fun t ht => ?_, ?_⟩
  · have ht0 : (0 : ℝ) ≤ t := ht
    rcases lt_trichotomy t 2 with h | h | h
    · refine (hA t ⟨ht0, h.le⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds h)) fun x hx => ⟨hx.1, hx.2⟩
    · subst h
      exact ((hA 2 ⟨by norm_num, le_rfl⟩).union (hB 2 (mem_Ici.2 le_rfl))).mono fun x hx => by
        rcases le_total x 2 with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
    · exact (hB t h.le).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h))
  · rw [hG2]; exact ⟨e1, e2, e3, e4, e5⟩

/-- Falkner–Skan with β = −1/10: a solution with f(0) = 0, p(0) = 0, p → 1 and q(0) ≥ 0.3192697599 (its velocity
overshoots one and returns from above). -/
theorem up_ten :
    ∃ f p q : ℝ → ℝ,
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt f (p η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt p (q η) (Ici 0) η) ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt q (-(f η * q η) - (-1 / 10) * (1 - p η ^ 2)) (Ici 0) η) ∧
      f 0 = 0 ∧ p 0 = 0 ∧ Tendsto p atTop (𝓝 1) ∧ 0.3192697599 ≤ q 0 := by
  obtain ⟨G, hG0, hG, g1, g2, g3, g4, g5⟩ := up_scaled
  have hF : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (G s).1) ((G s).2.1) (Ici 0) s :=
    fun s hs => (hG s hs).fst
  have hP : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (G s).2.1) ((G s).2.2) (Ici 0) s :=
    fun s hs => (hG s hs).snd.fst
  have hQ : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (G s).2.2)
      (-(10 * (G s).1 * (G s).2.2) + 1 - (G s).2.1 ^ 2) (Ici 0) s :=
    fun s hs => (hG s hs).snd.snd
  have I := Checked.FSRev.RUpInv.up_inv (K := 10) le_rfl hF hP hQ (η₀ := 2) (by norm_num) g1 g2 g3 g4 g5
  have hlim : Tendsto (fun s => (G s).2.1) atTop (𝓝 1) :=
    Checked.FSRev.RUpInv.pos_limit (K := 10) (by norm_num) hF hP hQ (a := 2) (by norm_num)
      (fun η hη => (I η hη).2.2.1) (fun η hη => (I η hη).1) (fun η hη => by linarith [(I η hη).2.2.2.2])
  have hQ' : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (G s).2.2)
      (-(10 * (G s).1 * (G s).2.2) - (-1) * (1 - (G s).2.1 ^ 2)) (Ici 0) s :=
    fun s hs => (hQ s hs).congr_deriv (by ring)
  set c := Real.sqrt 10 with hcd
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hc2 : c ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hchi : c < 317 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨A1, A2, A3⟩ := Checked.FalknerSkan.FSScale.scale hc hF hP hQ'
  refine ⟨fun s => c * (G (s / c)).1, fun s => (G (s / c)).2.1, fun s => (G (s / c)).2.2 / c,
    A1, A2, fun η hη => (A3 η hη).congr_deriv ?_, ?_, ?_, Checked.FalknerSkan.FSScale.scale_lim hc hlim, ?_⟩
  · rw [hc2]; ring
  · simp [hG0]
  · simp [hG0]
  · simp only [zero_div, hG0]
    rw [le_div_iff₀ hc]
    nlinarith

/-- The positive shear is needed in `fs_neg_tenth_monotone_lt`: the overshooting solution has a wall shear above the
bound. -/
theorem fs_neg_tenth_monotone_lt_h7 :
    necessity% Checked.FalknerSkan.NegWindow.fs_neg_tenth_monotone_lt 7 := by
  obtain ⟨f, p, q, a1, a2, a3, a4, a5, a6, a7⟩ := up_ten
  exact ⟨f, p, q, a1, a2, a3, a4, a5, a6, not_lt.2 a7⟩

/-- The positive shear of the second solution is needed in `fs_neg_decay_max_shear`: at β = −1/10 the overshooting
solution has a larger wall shear than the monotone decay-class solution. -/
theorem fs_neg_decay_max_shear_h16 :
    necessity% Checked.FalknerSkan.NegDecay.fs_neg_decay_max_shear 16 := by
  obtain ⟨f, p, q, b1, b2, b3, b4, b5, b6, b7, b8⟩ := Checked.FalknerSkan.NegTenth.fs_neg_tenth_exists_decay
  have hlt := Checked.FalknerSkan.NegWindow.fs_neg_tenth_monotone_lt f p q b1 b2 b3 b4 b5 b6 b7
  obtain ⟨f₂, p₂, q₂, a1, a2, a3, a4, a5, a6, a7⟩ := up_ten
  exact ⟨-1 / 10, by norm_num, f, p, q, f₂, p₂, q₂, b1, b2, b3, b4, b5, b6, b7, b8, a1, a2, a3, a4, a5, a6,
    not_le.2 (lt_of_lt_of_le hlt a7)⟩

end Checked.Trust.NecessityCJ
