# Writer brief W3: chart choice and the chart cover of a path (run 2026-12-16T1427Z)

Write `runs/2026-12-16T1427Z/O/curveperiods/closure/Cover.lean`, namespace `TargetO.CurveCover`, header `import Mathlib`.
Check with `/home/claude/w1/check.sh <abs path>` (serialises compiles; read its whole output). Standard axioms only,
no `sorry` in the final file, no `axiom`, no `native_decide`. Edit no other file.

## Part A: a nonzero maximal minor of the required shape (linear algebra)
```lean
theorem exists_minor {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℂ) (hN : 1 ≤ N) (hM : M.rank = N - 1) :
    ∃ (n : ℕ) (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m),
      (Matrix.of fun i j : Fin n => M (e i) (σ.symm (Sum.inl j))).det ≠ 0
```
(n is forced to be N − 1; one column, σ.symm (Sum.inr ()), is left out.) Route: rank = N−1 = dim of the column span;
pick N−1 linearly independent columns (`exists_linearIndependent` on the column set, or via `Matrix.rank` =
`finrank (span (range Mᵀ))`), then N−1 linearly independent rows of that m×(N−1) submatrix (row rank = column rank:
`Matrix.rank_transpose`), and `Matrix.det_ne_zero_of_..`/`LinearIndependent` ⇒ det ≠ 0 for a square matrix
(`Matrix.linearIndependent_rows_iff_isUnit`/`Matrix.linearIndependent_cols_iff_isUnit`). Build σ from the chosen
column embedding `Fin (N-1) ↪ Fin N` and the leftover column (`Fin.castOrderIso`, `Equiv.sumCompl`, or
`finSumFinEquiv`). Use any route that works; N = 1 is the case n = 0 (empty determinant = 1).

## Part B: Lebesgue-number partition of [0,1]
```lean
theorem exists_partition {X : Type*} [MetricSpace X] (γ : ℝ → X) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U (γ t)) :
    ∃ (k : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t k = 1 ∧ (∀ i, i < k → t i < t (i + 1)) ∧
      ∀ i, i < k → ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (t i) (t (i + 1)), γ u ∈ U (γ s)
```
Route: the sets `γ⁻¹' U (γ s) ∩ [0,1]` (s ∈ [0,1]) form a relatively open cover of the compact [0,1]; Lebesgue
number (`lebesgue_number_lemma_of_metric` on `Set.Icc 0 1`, or uniform continuity `CompactIccSpace`,
`IsCompact.uniformContinuousOn_of_continuous`) gives δ > 0; take t i = min (i/K) 1 with 1/K < δ, k = K.
Also prove `1 ≤ k` is possible (state it in the conclusion if convenient: add `0 < k`).

Hard limit about 40 minutes. If unfinished: keep proved lemmas complete, leave gaps as named `sorry` lemmas with exact
statements, and report which are open. Report `#print axioms` of both theorems (add while checking, remove after).
