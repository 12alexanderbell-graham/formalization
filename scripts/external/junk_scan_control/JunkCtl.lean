import Mathlib

/-! Control for `junk_scan.lean` (run 2026-12-18T1427Z): `planted` reaches a `limUnder` and an `sSup` through outside
definitions and must be reported; `clean` reaches only library constants and must report nothing. -/

open Filter

namespace JunkCtl

noncomputable def limOf (f : ℕ → ℝ) : ℝ := limUnder atTop f

noncomputable def supOf (f : ℕ → ℝ) : ℝ := sSup (Set.range f)

structure Wrapped (f : ℕ → ℝ) : Prop where
  bound : limOf f ≤ limOf f
  sup : supOf f ≤ supOf f

theorem planted (f : ℕ → ℝ) : Wrapped f := ⟨le_rfl, le_rfl⟩

theorem clean (f : ℕ → ℝ) (c : ℝ) (_h : Tendsto f atTop (nhds c)) : c ≤ c := le_rfl

end JunkCtl
