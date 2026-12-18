import Mathlib
import Closure.FlatJet.SliceFlat
import Readings.FlatJetA
import Readings.FlatJetB
import Readings.FlatJetC

/-! # The jet clause of each O83 flat-jet reading follows from Fréchet flatness (run 2026-12-18T0227Z)

For a function `h : ℝ × ℝ → ℝ` that is `C^∞` on an open `s ∋ 0` with every `iteratedFDeriv` zero at `0`, each
reader's `∂^α h (0)` is zero: A's `partialAlpha` and C's `partialOrder` are `iteratedFDeriv` applied to a tuple;
B's `pdAlpha` is iterated slice `deriv`, handled by `slice_jets_zero`. So each reading's jet clause reduces to
Fréchet flatness of `g_ij − δ_ij` at `0` (what `jet_flat_warped` and OpenAI's `assembledPatchTensor_all_jets_zero_at_origin`
give, after the coordinate change `flat_comp_equiv`). -/

namespace TargetO.FlatJet

open scoped ContDiff

theorem A_jet {h : ℝ × ℝ → ℝ} (hflat : ∀ n, iteratedFDeriv ℝ n h 0 = 0) (α : Fin 2 → ℕ) :
    ReaderA.partialAlpha α h 0 = 0 := by
  unfold ReaderA.partialAlpha; rw [hflat]; rfl

theorem C_jet {h : ℝ × ℝ → ℝ} (hflat : ∀ n, iteratedFDeriv ℝ n h 0 = 0) (α : ℕ × ℕ) :
    ReaderC.partialOrder h α 0 = 0 := by
  unfold ReaderC.partialOrder; rw [hflat]; rfl

theorem B_jet {h : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s) (h0 : (0 : ℝ × ℝ) ∈ s)
    (hh : ContDiffOn ℝ ∞ h s) (hflat : ∀ n, iteratedFDeriv ℝ n h 0 = 0) (α : ℕ × ℕ) :
    ReaderB.pdAlpha α h 0 = 0 :=
  slice_jets_zero hs h0 hh hflat α.1 α.2

end TargetO.FlatJet

#print axioms TargetO.FlatJet.A_jet
#print axioms TargetO.FlatJet.B_jet
#print axioms TargetO.FlatJet.C_jet
