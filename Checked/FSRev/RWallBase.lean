import Checked.FSSep.SFlow
import Checked.FSSep.SCellWC
import Checked.FSRev.RCell

/-! Falkner–Skan adverse pressure gradient with a free scaled coefficient, starts with a nonzero wall value of the
stream function or of the velocity (run 2026-12-02T1828Z): a global solution of the clamped field from every start, and
the side property of the chains used for those starts (inside the clamps with velocity below one). Module
`RWallBase`. -/

namespace Checked.FSRev.RWallBase
open Set Checked.Sim Checked.FSNeg.NBase Checked.FSSep.SBase Checked.FSSep.SFlow Checked.FSSep.SCellWC
  Checked.FSRev.RCell

/-- A solution of the clamped field on [0, T] from the start `y₀`, for every T > 0. -/
theorem local_solY (K T : ℝ) (hT : 0 < T) (y₀ : ℝ × ℝ × ℝ) : ∃ Y : ℝ → ℝ × ℝ × ℝ, Y 0 = y₀ ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (vS K t (Y t)) (Icc 0 T) t := by
  set L : ℝ := 2 * |K| * T + 4 * |K| + 5 with hL
  have hL0 : 0 ≤ L := by positivity
  have hPL : IsPicardLindelof (vS K) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT.le⟩
      y₀ (Real.toNNReal (L * T)) 0 (Real.toNNReal L)
      (Real.toNNReal (|K| * T + 4 * |K| + 4)) :=
    { lipschitzOnWith := fun t ht => (lip K ht).lipschitzOnWith
      continuousOn := fun x _ => (cont K x).continuousOn
      norm_le := fun t ht p _ => by
        rw [Real.coe_toNNReal _ hL0]; exact norm_le K ht p
      mul_max_le := by
        rw [Real.coe_toNNReal _ hL0, Real.coe_toNNReal _ (by positivity)]
        simp only [NNReal.coe_zero, sub_zero, sub_self]
        rw [max_eq_left hT.le] }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A solution of the clamped field on [0, ∞) from the start `y₀`. -/
theorem exists_solY (K : ℝ) (y₀ : ℝ × ℝ × ℝ) : ∃ Y : ℝ → ℝ × ℝ × ℝ, Y 0 = y₀ ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Y (vS K t (Y t)) (Ici 0) t := by
  have hex : ∀ n : ℕ, ∃ Y : ℝ → ℝ × ℝ × ℝ, Y 0 = y₀ ∧
      ∀ t ∈ Icc 0 ((n : ℝ) + 1), HasDerivWithinAt Y (vS K t (Y t)) (Icc 0 ((n : ℝ) + 1)) t :=
    fun n => local_solY K _ (by positivity) y₀
  choose sol hsol0 hsol using hex
  have hag : ∀ k n : ℕ, ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) + 1), s ≤ (n : ℝ) + 1 → sol k s = sol n s := by
    intro k n s hs hsn
    rcases le_total k n with hkn | hnk
    · have hkn' : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkn 1
      exact unique_right (by positivity) (hsol k)
        (fun t ht => (hsol n t ⟨ht.1, ht.2.trans hkn'⟩).mono (Icc_subset_Icc_right hkn'))
        ((hsol0 k).trans (hsol0 n).symm) hs
    · have hnk' : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnk 1
      exact (unique_right (by positivity) (hsol n)
        (fun t ht => (hsol k t ⟨ht.1, ht.2.trans hnk'⟩).mono (Icc_subset_Icc_right hnk'))
        ((hsol0 n).trans (hsol0 k).symm) ⟨hs.1, hsn⟩).symm
  refine ⟨fun t => sol (⌈t⌉₊) t, ?_, fun t ht => ?_⟩
  · simp [hsol0]
  · set n := ⌈t⌉₊ with hn
    have htn : t ≤ (n : ℝ) := Nat.le_ceil t
    have hlt : t < (n : ℝ) + 1 := by linarith
    have heq : ∀ s ∈ Ico (0 : ℝ) ((n : ℝ) + 1), sol (⌈s⌉₊) s = sol n s := by
      intro s hs
      refine hag _ n s ⟨hs.1, ?_⟩ hs.2.le
      have := Nat.le_ceil s; linarith
    have hnhds : Ico (0 : ℝ) ((n : ℝ) + 1) ∈ nhdsWithin t (Ici 0) := by
      have : Iio ((n : ℝ) + 1) ∈ nhds t := Iio_mem_nhds hlt
      have h2 := inter_mem_nhdsWithin (Ici (0 : ℝ)) this
      refine Filter.mem_of_superset h2 ?_
      intro s hs; exact ⟨hs.1, hs.2⟩
    have hd := (hsol n t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset hnhds (fun s hs => ⟨hs.1, hs.2.le⟩))
    have ht0 : sol (⌈t⌉₊) t = sol n t := rfl
    simp only
    rw [ht0]
    refine hd.congr_of_eventuallyEq ?_ (heq t ⟨ht, hlt⟩)
    exact Filter.mem_of_superset hnhds (fun s hs => heq s hs)

/-- The side property of the chains from a start with a nonzero wall value: inside the clamps and p < 1. -/
def PhiW (g p q : ℝ → ℝ) (t : ℝ) : Prop := (|g t| ≤ t + 2 ∧ |p t| ≤ 2 ∧ |q t| ≤ 2) ∧ p t < 1

theorem sideW_spec {K T : ℚ} (c : Cell) (hok : cellOK K T c = true) (hside : sideU c = true)
    {g p q : ℝ → ℝ} (hs : SolC (K : ℝ) T c.t0 g p q) (h0 : InBox c g p q) :
    ∀ t ∈ Icc (c.t0 : ℝ) (c.t0 + c.h), PhiW g p q t :=
  fun t ht => ⟨cell_box c hok hs h0 t ht, sideU_spec c hok hside hs h0 t ht⟩

end Checked.FSRev.RWallBase
