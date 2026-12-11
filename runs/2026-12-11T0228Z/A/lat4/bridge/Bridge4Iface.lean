import Closure.Bridge4Defs

/-! # A5 paper 4: definitional bridges between Anthropic's frozen definitions and readers A and B (statements)

Run 2026-12-11T0228Z (auditor). Each statement says that a frozen notion (`PaperDefs/P04`, `PaperDefs/Common/*` at
Anthropic's pin 6bb031d7) is the same number as the blind reader's notion of the same printed object. A false
statement here would be a meaning gap between the frozen statement and the paper as read blind.

Conventions: the frozen basis is the columns of `B`; reader A's basis is the rows of its matrix (so reader A gets
`Bᵀ`); reader B's basis is the columns. Elements of `ZMod q` are sent to the readers' representatives by `ZMod.val`. -/

open QL QL.Common QL.Euclid QL.P04

namespace Bridge4

/-! ## 1. The first minimum -/

theorem lambda1_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    successiveMinimum (latticeOf B) 1 = ReaderLat4A.lambda1 (fun i j => B j i) := by
  sorry

theorem lambda1_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    successiveMinimum (latticeOf B) 1 = ReaderLat4B.lam1 B := by
  sorry

/-! ## 2. The least normalized determinant of a sublattice -/

theorem ndmin_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    minNormalizedDet (latticeOf B) = ReaderLat4A.ndmin (fun i j => B j i) := by
  sorry

theorem ndmin_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    minNormalizedDet (latticeOf B) = ReaderLat4B.ndmin B := by
  sorry

/-! ## 3. The advantage of a test on LWE -/

theorem lwe_A {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4A.StatelessOracle) :
    (testA (n' := n') (m := m) (q := q) O).advantage α = ReaderLat4A.lweAdvantage n' m q α O := by
  sorry

theorem lwe_B {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4B.StatelessOracle) :
    (testB (n' := n') (m := m) (q := q) O).advantage α = ReaderLat4B.lweAdvantage O.acc n' m q α := by
  sorry

/-! ## 4. Regev's scheme: the IND-CPA advantage -/

theorem regev_A {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (acc : List Bool → ℝ)
    (hacc : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1) :
    cpaAdvantage α (advA (n' := n') (m := m) (q := q) acc) =
      |ReaderLat4A.regevAccept n' m q α acc false - ReaderLat4A.regevAccept n' m q α acc true| := by
  sorry

theorem regev_B (n k : ℕ) (hn : 2 ≤ n) (acc : List ReaderLat4B.Sym → ℝ) (hacc : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1) :
    cpaAdvantage (noiseRate k n) (advB n k acc) = ReaderLat4B.regevAdvantage acc n k := by
  sorry

/-! ## 5. Parameters -/

theorem clog_A (n : ℕ) : Nat.clog 2 n = ReaderLat4A.ceilLog2 n := by
  sorry

theorem largestExponent_A (c₀ n : ℕ) (hc₀ : 1 ≤ c₀) : largestExponent c₀ n = ReaderLat4A.kOf c₀ n := by
  sorry

theorem largestExponent_B (c₀ n : ℕ) (hn : 3 ≤ n) : largestExponent c₀ n = ReaderLat4B.kmax c₀ n := by
  sorry

theorem sampleCount_A (k n : ℕ) : sampleCount k n = ReaderLat4A.cor14m k n := rfl

theorem noiseRate_A (k n : ℕ) : noiseRate k n = ReaderLat4A.cor14alpha k n := by
  sorry

theorem noiseRate_B (k n : ℕ) : noiseRate k n = ReaderLat4B.regevAlpha n k := rfl

end Bridge4
