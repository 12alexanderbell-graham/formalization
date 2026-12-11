import Machine4.DefsT
import Readings.Lat4A

/-! Stub of writer T (the definition `MainTuringStmt` moved to `DefsT.lean` unchanged). Local check only. -/

open ReaderLat4A in
/-- Writer T: reader A's Theorem 1.2 (type of `ReaderLat4A.reading_thm_1_2`) from Anthropic's main theorem on
oracle Turing machines. -/
theorem Machine4.thm12A_of_main (hmain : ∀ c : ℝ, QL.P04.End.MainTuringStmt c) (c : ℝ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (P : Polynomial ℕ) (M : POTM),
      ∀ (n q k m p : ℕ) (α : ℝ) (a2 : ℚ),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α → α < 1 → ((a2 : ℚ) : ℝ) = α ^ 2 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / α ≤ (n : ℝ) ^ c → α * q ≥ (2 : ℝ) ^ ((n : ℝ) / 2) →
        ∀ B : Fin n → Fin n → ℚ, LinearIndependent ℚ B → ∀ d : ℚ, 0 < d →
        ∀ O : StatelessOracle, lweAdvantage (k * n) m q α O ≥ 1 / (p : ℝ) →
          ((lambda1 B ≤ d ∨
              lambda1 B > C * Real.sqrt k * n * T0_12 n k *
                (T0_12 n k / α) ^ ((1 : ℝ) / k) * d) →
            correctProb M O (thmInput n q k m p a2 B d) (lambda1 B) d ≥ 2 / 3) ∧
          RunsWithin M (thmInput n q k m p a2 B d)
            (((n : ℝ) * Real.log n ^ k) ^ C *
              ((P.eval (thmInput n q k m p a2 B d).length : ℕ) : ℝ)) := by
  sorry

example (hmain : ∀ c : ℝ, QL.P04.End.MainTuringStmt c) :
    type_of% (@Machine4.thm12A_of_main hmain) = type_of% @ReaderLat4A.reading_thm_1_2 := rfl
