import Closure.Bridge4Lambda
import Closure.Bridge4Ndmin
import Closure.Bridge4Lwe
import Closure.Bridge4Regev

/-! # A5 paper 4 bridges, assembled (run 2026-12-11T0228Z, auditor)

Each statement below is the text of `Bridge4Iface.lean`, elaborated afresh and closed by the writers' theorem of
the same name; so the proved statements are the interface statements. -/

open QL QL.Common QL.Euclid QL.P04 Bridge4

namespace Bridge4Final

theorem lambda1_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    successiveMinimum (latticeOf B) 1 = ReaderLat4A.lambda1 (fun i j => B j i) := by apply Bridge4.lambda1_A <;> assumption

theorem lambda1_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    successiveMinimum (latticeOf B) 1 = ReaderLat4B.lam1 B := by apply Bridge4.lambda1_B <;> assumption

theorem ndmin_A {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    minNormalizedDet (latticeOf B) = ReaderLat4A.ndmin (fun i j => B j i) := by apply Bridge4.ndmin_A <;> assumption

theorem ndmin_B {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    minNormalizedDet (latticeOf B) = ReaderLat4B.ndmin B := by apply Bridge4.ndmin_B <;> assumption

theorem lwe_A {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4A.StatelessOracle) :
    (testA (n' := n') (m := m) (q := q) O).advantage α = ReaderLat4A.lweAdvantage n' m q α O := by apply Bridge4.lwe_A <;> assumption

theorem lwe_B {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4B.StatelessOracle) :
    (testB (n' := n') (m := m) (q := q) O).advantage α = ReaderLat4B.lweAdvantage O.acc n' m q α := by apply Bridge4.lwe_B <;> assumption

theorem regev_A {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (acc : List Bool → ℝ)
    (hacc : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1) :
    cpaAdvantage α (advA (n' := n') (m := m) (q := q) acc) =
      |ReaderLat4A.regevAccept n' m q α acc false - ReaderLat4A.regevAccept n' m q α acc true| := by apply Bridge4.regev_A <;> assumption

theorem regev_B (n k : ℕ) (hn : 2 ≤ n) (acc : List ReaderLat4B.Sym → ℝ) (hacc : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1) :
    cpaAdvantage (noiseRate k n) (advB n k acc) = ReaderLat4B.regevAdvantage acc n k := by apply Bridge4.regev_B <;> assumption

theorem clog_A (n : ℕ) : Nat.clog 2 n = ReaderLat4A.ceilLog2 n := by apply Bridge4.clog_A <;> assumption

theorem largestExponent_A (c₀ n : ℕ) (hc₀ : 1 ≤ c₀) : largestExponent c₀ n = ReaderLat4A.kOf c₀ n := by apply Bridge4.largestExponent_A <;> assumption

theorem largestExponent_B (c₀ n : ℕ) (hn : 3 ≤ n) : largestExponent c₀ n = ReaderLat4B.kmax c₀ n := by apply Bridge4.largestExponent_B <;> assumption

theorem sampleCount_A (k n : ℕ) : sampleCount k n = ReaderLat4A.cor14m k n := by apply Bridge4.sampleCount_A <;> assumption

theorem noiseRate_A (k n : ℕ) : noiseRate k n = ReaderLat4A.cor14alpha k n := by apply Bridge4.noiseRate_A <;> assumption

theorem noiseRate_B (k n : ℕ) : noiseRate k n = ReaderLat4B.regevAlpha n k := by apply Bridge4.noiseRate_B <;> assumption

end Bridge4Final

#print axioms Bridge4Final.lambda1_A
#print axioms Bridge4Final.lambda1_B
#print axioms Bridge4Final.ndmin_A
#print axioms Bridge4Final.ndmin_B
#print axioms Bridge4Final.lwe_A
#print axioms Bridge4Final.lwe_B
#print axioms Bridge4Final.regev_A
#print axioms Bridge4Final.regev_B
#print axioms Bridge4Final.clog_A
#print axioms Bridge4Final.largestExponent_A
#print axioms Bridge4Final.largestExponent_B
#print axioms Bridge4Final.sampleCount_A
#print axioms Bridge4Final.noiseRate_A
#print axioms Bridge4Final.noiseRate_B
