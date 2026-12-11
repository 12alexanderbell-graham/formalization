import Machine4.DefsT13
import Readings.Lat4A

/-! Stub of writer T13 (run 2026-12-11T0428Z): reader A's Theorem 1.3 from Anthropic's `easy_turing`. Local check only. -/

open ReaderLat4A in
theorem Machine4.thm13A_of_easy (heasy : ∀ c : ℝ, QL.P04.End.EasyTuringStmt c) (c : ℝ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (P : Polynomial ℕ) (M : POTM),
      ∀ (n q k m p : ℕ) (α : ℝ) (a2 : ℚ),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α → α < 1 → ((a2 : ℚ) : ℝ) = α ^ 2 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / α ≤ (n : ℝ) ^ c → α * q ≥ (2 : ℝ) ^ ((n : ℝ) / 2) →
        ∀ B : Fin n → Fin n → ℚ, LinearIndependent ℚ B → ∀ d : ℚ, 0 < d →
        ∀ O : StatelessOracle, lweAdvantage (k * n) m q α O ≥ 1 / (p : ℝ) →
          ((ndmin B ≤ d ∨
              ndmin B > C * Real.sqrt ((k : ℝ) * n) * T0_13 n k *
                (T0_13 n k / α) ^ ((1 : ℝ) / k) * d) →
            correctProb M O (thmInput n q k m p a2 B d) (ndmin B) d ≥ 2 / 3) ∧
          RunsWithin M (thmInput n q k m p a2 B d)
            ((n : ℝ) ^ (C * k) * ((P.eval (thmInput n q k m p a2 B d).length : ℕ) : ℝ)) := by
  sorry

example (heasy : ∀ c : ℝ, QL.P04.End.EasyTuringStmt c) :
    type_of% (@Machine4.thm13A_of_easy heasy) = type_of% @ReaderLat4A.reading_thm_1_3 := rfl
