import F3.Defs
import ConsistencyDefs.Turing

/-! # R2: a polynomial-time Mathlib `TM2` function is computed by reader F's machine (run 2026-12-11T2228Z).
Statements fixed. -/

namespace F3

theorem machineF (F : List Bool → List Bool) (hF : Crypto.Complexity.TM2.PolyTimeStr F) :
    ∃ (M : ReaderLat3F.Machine) (p : Polynomial ℕ), M.PolyTime p ∧
      ∀ w r : List Bool, r.length = p.eval w.length → M.OutputsWithin w r (p.eval w.length) (F w) := by
  sorry

theorem outputs_unique (M : ReaderLat3F.Machine) (w r : List Bool) (T T' : ℕ) (o o' : List Bool)
    (h : M.OutputsWithin w r T o) (h' : M.OutputsWithin w r T' o') : o = o' := by
  sorry

end F3
