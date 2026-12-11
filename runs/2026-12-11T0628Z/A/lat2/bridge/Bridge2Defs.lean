import PaperDefs.P02
import Readings.Lat2A
import Readings.Lat2B

/-! # A5 paper 2 bridges: definitions only

Run 2026-12-11T0628Z (auditor). The frozen statements live in `EuclideanSpace ℝ (Fin n)` with rational vectors sent
there by `toSpace`; readers A and B use plain `Fin n → ℝ`. -/

open QL QL.Common

namespace Bridge2

/-- A point of the frozen Euclidean space as a plain real vector (the readers' `Vec n`). -/
def ev {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ := fun i => x i

/-- A frozen sublattice as reader B's submodule of `Fin n → ℝ`. -/
noncomputable def subB {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Submodule ℤ (Fin n → ℝ) :=
  Submodule.span ℤ (ev '' (L : Set (EuclideanSpace ℝ (Fin n))))

/-- Rational vectors as real vectors. -/
def rv {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i => (v i : ℝ)

/-- A family of rational vectors as real vectors. -/
def rvs {k n : ℕ} (v : Fin k → Fin n → ℚ) : Fin k → Fin n → ℝ := fun i => rv (v i)

/-- An element of `ZMod q` as reader A's and B's `Fin q`. -/
def zf {q : ℕ} [NeZero q] (a : ZMod q) : Fin q := ⟨a.val, ZMod.val_lt a⟩

end Bridge2
