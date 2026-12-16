# Writer brief W2: the word-series algebra for Chen's formula (run 2026-12-16T1427Z)

Write `runs/2026-12-16T1427Z/O/curveperiods/closure/Words.lean`, namespace `TargetO.CurveWords`, header `import Mathlib`
and `import Closure.CurveChen`. Check with `/home/claude/w1/check.sh <abs path>` (serialises compiles; read its whole
output). Standard axioms only, no `sorry` in the final file, no `axiom`, no `native_decide`. Edit no other file.

Read first `runs/2026-12-16T1227Z/O/curveperiods/closure/Chen.lean` (`J a w t`, `J_concat_ii`, `J_reflect_zero`,
`J_affine`). Chen's formula says: with series `S a b : List α → ℂ`, `S a b w = J a (w.map ℓ) b`, one has
`S a c = S b c ⋆ S a b` for the product below. The goal of this file is the algebra that turns detours into a
telescoping product, so that the iterated integral along γ is a polynomial in iterated integrals along pieces with
algebraic endpoints.

## Part A: the product (all for an arbitrary type `α`, values in a commutative ring `R`, then use `R = ℂ`)
```lean
def conv {α R : Type*} [CommRing R] (x y : List α → R) : List α → R :=
  fun w => ∑ k ∈ Finset.range (w.length + 1), x (w.take k) * y (w.drop k)
def one {α R : Type*} [CommRing R] : List α → R := fun w => if w = [] then 1 else 0
theorem conv_assoc (x y z) : conv (conv x y) z = conv x (conv y z)
theorem one_conv (x) : conv one x = x
theorem conv_one (x) : conv x one = x
/-- values in a subring stay there -/
theorem conv_mem {S : Type*} [SetLike S R] [SubringClass S R] (T : S) (x y : List α → R)
    (hx : ∀ w, x w ∈ T) (hy : ∀ w, y w ∈ T) : ∀ w, conv x y w ∈ T
```
(Hint for associativity: write the sum over splittings `w = u ++ v` as a sum over `Finset.range` and use
`List.take_take`, `List.drop_drop`, `List.take_drop`-type lemmas, or reindex both sides as sums over pairs
`(i, j)` with `i ≤ j ≤ w.length`: `Finset.sum_sigma'`/`Finset.sum_comm'`.)

## Part B: telescoping
For `k : ℕ`, `a d dbar : ℕ → List α → R` with `∀ i, conv (dbar i) (d i) = one` (detour i cancels),
define `P i := conv (d (i + 1)) (conv (a i) (dbar i))` and the ordered products
`prodL (x : ℕ → List α → R) : ℕ → List α → R`, `prodL x 0 = one`, `prodL x (i+1) = conv (x i) (prodL x i)`
(so `prodL x k = x (k-1) ⋆ … ⋆ x 0`). Prove
```lean
-- the content: P (k-1) ⋆ … ⋆ P 0 = d k ⋆ (a (k-1) ⋆ … ⋆ a 0) ⋆ dbar 0, for k ≥ 1:
theorem telescope (k : ℕ) (hk : 1 ≤ k) : prodL P k = conv (d k) (conv (prodL a k) (dbar 0))
```
(uses `conv (dbar i) (d i) = one` only for 1 ≤ i ≤ k - 1; you may weaken the hypothesis to that range.) State and prove that (for all k ≥ 1, by induction), plus the corollary when `d k = one` and
`dbar 0 = one`: `prodL P k = prodL a k`.

## Part C: Chen for many cut points
For `J` from Chen.lean, letters `ℓ : α → ℝ → ℂ` with `∀ x u v, IntervalIntegrable (ℓ x) volume u v`, and
`S a b : List α → ℂ := fun w => J a (w.map ℓ) b`, prove `S a c = conv (S b c) (S a b)` (from `J_concat_ii`;
`List.map_take`, `List.map_drop`), and for a cut sequence `t : ℕ → ℝ`:
`S (t 0) (t k) = prodL (fun i => S (t i) (t (i + 1))) k` (induction on k). Also, under `J_reflect_zero`'s oddness
hypothesis about `b` for every letter, `S a (2 * b - a) = one`.

Hard limit about 40 minutes. If unfinished: keep proved lemmas complete, leave gaps as named `sorry` lemmas with exact
statements, and report which are open. Report `#print axioms` of each main theorem (add while checking, remove after).
