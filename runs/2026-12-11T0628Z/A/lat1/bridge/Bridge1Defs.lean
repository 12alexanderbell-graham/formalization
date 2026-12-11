import PaperDefs.P01.PartOne
import Readings.Lat1A
import Readings.Lat1B

/-! # A5 paper 1 (Part 1) bridges: definitions only

Run 2026-12-11T0628Z (auditor). The frozen statements write a dual vector `y` by the integers `n = b(y, e_i)`
(`QL.P01.dualVector G n = G⁻¹ n`); readers A and B write it by its rational coordinates. An output law on the
frozen side is a mass function `p` on `ℤ^m`; the readers see its image under `dualVector`. -/

open QL QL.P01

namespace Bridge1

/-- The law `p` on the integers `b(y, e_i)`, as a law on rational coordinates (reader A's `Λ_ℚ`). -/
noncomputable def pushA {m : ℕ} (G : Square m) (p : (Fin m → ℤ) → ENNReal) (y : Fin m → ℚ) : ENNReal :=
  ∑' n, if dualVector G n = y then p n else 0

/-- The same law as reader B's law of a decoded output (`none`, an undecodable output, has mass 0). -/
noncomputable def pushB {m : ℕ} (G : Square m) (p : (Fin m → ℤ) → ENNReal) : Option (Fin m → ℚ) → ENNReal
  | none => 0
  | some y => pushA G p y

/-- The probabilities of sets of outputs that the frozen `Samples` reads, for a mass function `p`. -/
noncomputable def probOf {m : ℕ} (p : (Fin m → ℤ) → ENNReal) (S : Set (Fin m → ℤ)) : ℝ :=
  (∑' n : S, p n).toReal

end Bridge1
