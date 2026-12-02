import Mathlib

/-!
Reader C, family `threshold` (O85): sharp threshold bound for monotone graph properties.

Graphs on `n` vertices are configurations `Edge n → Bool` on the off-diagonal unordered
pairs of `Fin n`. Probability `mu`, threshold `pthr`, and the claimed bound.
-/

namespace ReaderC

open scoped Classical

/-- Edges of the complete simple graph on `Fin n`: unordered pairs that are not diagonal. -/
abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- An edge configuration: each edge is present (`true`) or absent (`false`). -/
abbrev Config (n : ℕ) := Edge n → Bool

/-- Action of a vertex permutation on edges. The image of a non-diagonal pair under an
injective map is non-diagonal, by `Sym2.isDiag_map`. -/
def permEdge (n : ℕ) (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨Sym2.map (⇑σ) e.1, by
    rw [Sym2.isDiag_map σ.injective]
    exact e.2⟩

/-- A graph property: a set of configurations invariant under every vertex permutation.
Invariance is stated as: `x ∈ P` iff the relabelled configuration `x ∘ permEdge σ` is in `P`,
for every `σ` and every `x`. -/
def IsGraphProperty (n : ℕ) (P : Set (Config n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ x : Config n,
    x ∈ P ↔ (fun e => x (permEdge n σ e)) ∈ P

/-- Increasing (monotone): if `x ≤ y` pointwise (edges of `x` are among those of `y`) and
`x ∈ P`, then `y ∈ P`. The order on `Bool` is `false ≤ true`. -/
def IsIncreasing (n : ℕ) (P : Set (Config n)) : Prop :=
  ∀ x y : Config n, x ≤ y → x ∈ P → y ∈ P

/-- Nontrivial: neither empty nor the whole space. -/
def IsNontrivial (n : ℕ) (P : Set (Config n)) : Prop :=
  P.Nonempty ∧ P ≠ Set.univ

/-- Product weight of a configuration when each edge is present independently with
probability `p`. Only meaningful for `p` in `[0, 1]`. -/
noncomputable def weight (n : ℕ) (p : ℝ) (x : Config n) : ℝ :=
  ∏ e : Edge n, (if x e then p else 1 - p)

/-- `mu_p(P)`: the probability under the product measure with parameter `p` that the
random configuration lies in `P`. Finite sum over all configurations. -/
noncomputable def mu (n : ℕ) (p : ℝ) (P : Set (Config n)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ∈ P), weight n p x

/-- `p_a(P) = inf {p in [0,1] : mu_p(P) >= a}`. For a nontrivial increasing `P` and `0 < a < 1`,
the set is nonempty (at `p = 1`, `mu_1(P)` equals 1 because the all-present configuration lies
in `P` by monotonicity) and bounded below by `0`, so `sInf` is the genuine infimum. The Lean
statement below does not carry these facts; they are not junk-value cases for the claimed
hypotheses. -/
noncomputable def pthr (n : ℕ) (a : ℝ) (P : Set (Config n)) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ mu n p P}

/-- Theorem 1.1 (Friedgut--Kalai sharp-threshold conjecture), with the explicit constant
`2^19` as written in the theorem display. The abstract states it with a universal constant `C`;
the reading takes the explicit `2^19` from the theorem display. Natural logarithms throughout. -/
theorem reading_threshold (n : ℕ) (hn : 2 ≤ n) (P : Set (Config n))
    (hP : IsGraphProperty n P) (hinc : IsIncreasing n P) (hnt : IsNontrivial n P)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    pthr n (1 - ε) P - pthr n ε P
      ≤ (2 : ℝ) ^ 19 / (Real.log (n : ℝ)) ^ 2 * Real.log (1 / (2 * ε)) := sorry

/-
## Comment block: ambiguities and choices

1. Vertices are `Fin n`, `n` counts vertices (the text says `n` always counts vertices).
   `2 <= n` is a hypothesis, so `Real.log n > 0` and the division is not by zero.
2. Edge coordinates are the off-diagonal unordered pairs `Sym2 (Fin n)` with `IsDiag` false.
   Loops are not edges; the text's `E_n = binom([n], 2)` is exactly this set.
3. Configurations are `Edge n -> Bool`; the text identifies graphs with `{0,1}^{E_n}`.
   `true` means the edge is present.
4. Permutation invariance: the text says "invariant under every permutation of `[n]`".
   Written as: for every `sigma` and every `x`, `x in P <-> x composed with the relabelling
   in P`. This is equivalent to the set being a union of orbits of the permutation action.
5. Increasing: `x <= y` in `Bool` pointwise order (`false <= true`), so `x` has fewer or
   equal edges than `y` as sets; membership is preserved when adding edges.
6. Nontrivial: `P.Nonempty` and `P != Set.univ`, as stated in the text.
7. `mu_p`: the product weight `prod_e (if x e then p else 1 - p)`. For `p` in `[0,1]` the
   weights are nonnegative and sum to 1 over all configurations; the Lean definition does not
   prove this, it is not needed for the statement.
8. `p_a`: `sInf` of the set `{p in [0,1] : a <= mu_p(P)}`. Junk value avoidance: as explained in
   the docstring of `pthr`, for nontrivial increasing `P` and `0 < a < 1` the set is nonempty and
   bounded below, so `sInf` is not the empty-set junk value `0` and not the unbounded junk value.
   The theorem does not add those hypotheses, so the statement itself is only faithful under them,
   which hold for every `P` satisfying the theorem's hypotheses.
9. The constant: the theorem display gives `2^19 / (log n)^2 * log(1/(2 eps))`. The abstract
   gives `C log(1/(2 eps)) / (log n)^2` for a universal `C`. The reading uses `2^19`.
10. `Real.log (1 / (2 * eps))` with `eps > 0` is the log of a positive number, so no junk.
11. Not formalized: nothing else from the excerpt; the excerpt contains only the statement and
    the introduction's background paragraph (Kahn--Kalai--Linial, Bourgain et al., Friedgut--Kalai).
-/

end ReaderC
