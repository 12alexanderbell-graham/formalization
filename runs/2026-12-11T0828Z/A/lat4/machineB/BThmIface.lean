import Machine4.DefsT
import Machine4.DefsT13
import Readings.Lat4B

/-! Stubs of the two glue writers for reader B (run 2026-12-11T0828Z). Local check only: each statement is checked by
`rfl` against the type of reader B's reading. -/

open ReaderLat4B in
/-- Writer TB: reader B's Theorem 1.2 (type of `ReaderLat4B.reading_thm_1_2`) from Anthropic's `main_turing`. -/
theorem Machine4.thm12B_of_main (hmain : ∀ c : ℝ, QL.P04.End.MainTuringStmt c) (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : OracleTM) (a e : ℕ),
      ∀ (n k m p q : ℕ) (α2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ) (O : StatelessOracle),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α2 → α2 < 1 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / Real.sqrt (α2 : ℝ) ≤ (n : ℝ) ^ c →
        (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.sqrt (α2 : ℝ) * q →
        B.det ≠ 0 → 0 < d →
        1 / (p : ℝ) ≤ lweAdvantage O.acc (k * n) m q (Real.sqrt (α2 : ℝ)) →
        let w := encGap [n, k, m, p, q] [α2, d] B
        let T₀ : ℝ := Real.log n + Real.sqrt ((k : ℝ) * Real.log (Real.log n))
        let γ : ℝ := C * Real.sqrt k * n * T₀ * (T₀ / Real.sqrt (α2 : ℝ)) ^ ((1 : ℝ) / k)
        let τ : ℝ := ((n : ℝ) * (Real.log n) ^ k) ^ C * ((a : ℝ) * (w.length : ℝ) ^ e)
        RunsWithin M w ⌊τ⌋₊ ∧
          ((lam1 B ≤ (d : ℝ) ∨ γ * (d : ℝ) < lam1 B) →
            2 / 3 ≤ pCorrect M w O.acc ⌊τ⌋₊ (lam1 B ≤ (d : ℝ))) := by
  sorry

example (hmain : ∀ c : ℝ, QL.P04.End.MainTuringStmt c) :
    type_of% (@Machine4.thm12B_of_main hmain) = type_of% @ReaderLat4B.reading_thm_1_2 := rfl

open ReaderLat4B in
/-- Writer TB13: reader B's Theorem 1.3 (type of `ReaderLat4B.reading_thm_1_3`) from Anthropic's `easy_turing`. -/
theorem Machine4.thm13B_of_easy (heasy : ∀ c : ℝ, QL.P04.End.EasyTuringStmt c) (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : OracleTM) (a e : ℕ),
      ∀ (n k m p q : ℕ) (α2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ) (O : StatelessOracle),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α2 → α2 < 1 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / Real.sqrt (α2 : ℝ) ≤ (n : ℝ) ^ c →
        (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.sqrt (α2 : ℝ) * q →
        B.det ≠ 0 → 0 < d →
        1 / (p : ℝ) ≤ lweAdvantage O.acc (k * n) m q (Real.sqrt (α2 : ℝ)) →
        let w := encGap [n, k, m, p, q] [α2, d] B
        let T₀ : ℝ := Real.log n + Real.sqrt ((k : ℝ) * Real.log n)
        let γ : ℝ := C * Real.sqrt ((k : ℝ) * n) * T₀ * (T₀ / Real.sqrt (α2 : ℝ)) ^ ((1 : ℝ) / k)
        let τ : ℝ := (n : ℝ) ^ (C * k) * ((a : ℝ) * (w.length : ℝ) ^ e)
        RunsWithin M w ⌊τ⌋₊ ∧
          ((ndmin B ≤ (d : ℝ) ∨ γ * (d : ℝ) < ndmin B) →
            2 / 3 ≤ pCorrect M w O.acc ⌊τ⌋₊ (ndmin B ≤ (d : ℝ))) := by
  sorry

example (heasy : ∀ c : ℝ, QL.P04.End.EasyTuringStmt c) :
    type_of% (@Machine4.thm13B_of_easy heasy) = type_of% @ReaderLat4B.reading_thm_1_3 := rfl
