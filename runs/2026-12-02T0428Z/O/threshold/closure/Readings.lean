import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of threshold, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/threshold/A/reading.lean

/-!
# Reader A: O85, a sharp threshold bound for monotone graph properties

Blind reading of Theorem 1.1 (the Friedgut-Kalai sharp-threshold conjecture) from
`threshold/sources/excerpts.tex`. Graphs on `n` vertices are edge configurations
`E_n → Bool`, where `E_n` is the set of two-element subsets of `Fin n`.
-/

namespace ReaderA

open Finset

/-- `E_n = binom([n], 2)`: the edges of the complete simple graph on `n` vertices,
as the non-diagonal unordered pairs of `Fin n`. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- A graph on `n` vertices, identified with an element of `{0,1}^{E_n}`
(`true` = edge present). -/
abbrev Config (n : ℕ) : Type := Edge n → Bool

/-- A vertex permutation `σ` of `[n]` acting on edges. -/
def permEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨Sym2.map σ e.1, fun h => e.2 ((Sym2.isDiag_map σ.injective).mp h)⟩

/-- The graph obtained by relabelling the vertices of `x` by `σ`
(edge `e` is present iff `σ e` is present in `x`). -/
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  fun e => x (permEdge σ e)

/-- A graph property: a family of configurations invariant under every permutation of `[n]`. -/
def IsGraphProperty {n : ℕ} (P : Set (Config n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Config n), x ∈ P → relabel σ x ∈ P

/-- Increasing (monotone): adding edges preserves membership. The order on `Config n` is
the pointwise order on `Bool` (`false ≤ true`), i.e. `x ≤ y` iff every edge of `x` is an
edge of `y`. -/
def IsIncreasing {n : ℕ} (P : Set (Config n)) : Prop :=
  ∀ x y : Config n, x ≤ y → x ∈ P → y ∈ P

/-- Nontrivial: neither empty nor the whole space. -/
def IsNontrivial {n : ℕ} (P : Set (Config n)) : Prop :=
  P ≠ ∅ ∧ P ≠ Set.univ

/-- Probability weight of a configuration `x` when edges are present independently with
probability `p`. -/
def weight {n : ℕ} (p : ℝ) (x : Config n) : ℝ :=
  ∏ e : Edge n, if x e then p else 1 - p

open scoped Classical in
/-- `μ_p(𝒫)`: the probability that the random graph `G(n,p)` belongs to `𝒫`. -/
noncomputable def mu {n : ℕ} (p : ℝ) (P : Set (Config n)) : ℝ :=
  ∑ x : Config n, if x ∈ P then weight p x else 0

/-- `p_a(𝒫) = inf { p ∈ [0,1] : μ_p(𝒫) ≥ a }`. -/
noncomputable def pThreshold {n : ℕ} (P : Set (Config n)) (a : ℝ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ mu p P}

/-- Theorem 1.1 (Friedgut-Kalai sharp-threshold conjecture), with the explicit
constant `2^19` and natural logarithms. -/
theorem reading_theorem_1_1 (n : ℕ) (hn : 2 ≤ n) (P : Set (Config n))
    (hP : IsGraphProperty P) (hinc : IsIncreasing P) (hnt : IsNontrivial P)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    pThreshold P (1 - ε) - pThreshold P ε
      ≤ (2 : ℝ) ^ 19 / (Real.log n) ^ 2 * Real.log (1 / (2 * ε)) := sorry

/-
Ambiguities and choices.

* Edge set `E_n`. Taken as the subtype of `Sym2 (Fin n)` of non-diagonal pairs, i.e. the
  two-element subsets of `[n]` (vertices are `Fin n` instead of `{1,…,n}`; only the
  cardinality matters). A graph is a function `E_n → Bool`, `true` meaning "edge present"
  (the text's `{0,1}`).
* Invariance "under every permutation of [n]". Encoded as closure under `relabel σ` for
  every `σ`. `relabel σ` is the action of `σ⁻¹` (or `σ`, depending on convention); since the
  condition quantifies over all permutations, the convention does not matter.
* "Increasing / monotone: adding edges preserves membership". Encoded as upward closure
  for the pointwise order on `Bool` (`false ≤ true`). Adding several edges at once is the
  same as adding them one by one, so this is equivalent to the single-edge reading.
* "Nontrivial: neither empty nor the whole space": `P ≠ ∅ ∧ P ≠ Set.univ`.
* `μ_p(𝒫)`. Written as the explicit finite sum of product weights
  `∏_e (p if e present else 1 - p)` over configurations in `𝒫`. This is the product
  Bernoulli measure; it is used only for `p ∈ [0,1]` in `p_a`, so the formula never leaves
  its probabilistic meaning there. Membership in `P` is decided classically.
* `p_a(𝒫)` is the infimum over `p ∈ [0,1]`, written with `sInf` on `ℝ`. Junk-value check:
  the set is bounded below by `0` (it lies in `[0,1]`), and for a nontrivial increasing `𝒫`
  it is nonempty, since `𝒫` contains the complete graph and `μ_1(𝒫) = 1 ≥ a` for `a < 1`.
  So `sInf` is the honest infimum for every hypothesis set of the theorem; the text defines
  `p_a` only for `0 < a < 1`, and the theorem uses `a = ε` and `a = 1 - ε`, both in `(0,1)`
  because `0 < ε < 1/2`. The definition takes `a` without that hypothesis; it is only
  applied inside the theorem where the hypothesis holds.
* Logarithms are natural (`Real.log`), as the text says. `Real.log n` with `n ≥ 2` is
  positive, so `(log n)^2 > 0` and the division is honest (no `x / 0`). `log(1/(2ε))` has
  argument `> 1` because `0 < ε < 1/2`, so it is the log of a positive number.
* The real subtraction `p_{1-ε} - p_ε` is in `ℝ`, no truncation.
* The constant is the explicit `2^19` of display (eq:threshold); the abstract's
  "universal constant C" is the weaker form and is implied.
* `n` counts vertices, not edge coordinates (as the text stresses): the bound uses
  `Real.log n` with `n` the number of vertices.
-/

end ReaderA

-- ===== reader B: runs/2026-12-02T0428Z/O/threshold/B/reading.lean

/-! Reader B, target O85: a sharp threshold bound for monotone graph properties. -/

namespace ReaderB
namespace Threshold

open scoped Classical

/-- The edge set `E_n`: unordered pairs of distinct vertices of `[n]`. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- A graph on `n` vertices, identified with an element of `{0,1}^{E_n}`. -/
abbrev Config (n : ℕ) : Type := Edge n → Bool

/-- A vertex permutation acts on edges. -/
def Edge.act {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨Sym2.map σ e.1, by rw [Sym2.isDiag_map σ.injective]; exact e.2⟩

/-- A vertex permutation acts on graphs: `σ x` has edge `σ e` iff `x` has edge `e`. -/
def Config.act {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  fun e => x (Edge.act σ⁻¹ e)

/-- A graph property: a family invariant under every permutation of `[n]`. -/
def IsGraphProperty {n : ℕ} (P : Set (Config n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Config n), x ∈ P ↔ Config.act σ x ∈ P

/-- Increasing: adding edges preserves membership. -/
def IsIncreasing {n : ℕ} (P : Set (Config n)) : Prop :=
  ∀ x y : Config n, (∀ e, x e = true → y e = true) → x ∈ P → y ∈ P

/-- Nontrivial: neither empty nor the whole space. -/
def IsNontrivial {n : ℕ} (P : Set (Config n)) : Prop :=
  P.Nonempty ∧ P ≠ Set.univ

/-- `μ_p(P)`: probability that the product measure with edge probability `p` lands in `P`. -/
noncomputable def mu {n : ℕ} (p : ℝ) (P : Set (Config n)) : ℝ :=
  ∑ x : Config n with x ∈ P, ∏ e : Edge n, (if x e = true then p else 1 - p)

/-- The set whose infimum is `p_a(P)`. -/
def thresholdSet {n : ℕ} (P : Set (Config n)) (a : ℝ) : Set ℝ :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ mu p P}

/-- `p_a(P) = inf {p ∈ [0,1] : μ_p(P) ≥ a}`. -/
noncomputable def pa {n : ℕ} (P : Set (Config n)) (a : ℝ) : ℝ :=
  sInf (thresholdSet P a)

/-- The infimum is of a nonempty set (so `pa` is not the junk value `0` of `sInf ∅`). -/
theorem readingThresholdSetNonempty (n : ℕ) (hn : 2 ≤ n) (P : Set (Config n))
    (hP : IsGraphProperty P) (hinc : IsIncreasing P) (hnt : IsNontrivial P)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (thresholdSet P a).Nonempty := sorry

/-- The set is bounded below (by `0`), so `sInf` is the genuine infimum. -/
theorem readingThresholdSetBddBelow (n : ℕ) (P : Set (Config n)) (a : ℝ) :
    BddBelow (thresholdSet P a) := sorry

/-- Theorem 1.1, with the constant `2^19`. -/
theorem readingThreshold (n : ℕ) (hn : 2 ≤ n) (P : Set (Config n))
    (hP : IsGraphProperty P) (hinc : IsIncreasing P) (hnt : IsNontrivial P)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    pa P (1 - ε) - pa P ε ≤ (2 : ℝ) ^ 19 / (Real.log n) ^ 2 * Real.log (1 / (2 * ε)) := sorry

end Threshold
end ReaderB

/- AMBIGUITIES AND CHOICES.
1. Graphs: `Edge n` is the subtype of non-diagonal `Sym2 (Fin n)` (this is `E_n`, size n choose 2);
   a graph is `Edge n → Bool` (indicator in `{0,1}^{E_n}`), vertices `Fin n` standing for `[n]`.
2. Permutation action: `σ` sends edge `{i,j}` to `{σ i, σ j}`; `(σ x)(e) = x(σ⁻¹ e)`. Invariance
   is required for all `σ` and both directions (an iff), equivalent to the one-directional text.
3. `μ_p`: a finite sum over graphs in `P` of the product of `p` (edge present) and `1 - p`
   (absent), so no `0^0` or power junk. Defined for all real `p`; the paper only uses `p ∈ [0,1]`.
4. `p_a` is `sInf` of `{p ∈ [0,1] | a ≤ μ_p P}`. Junk avoidance: for increasing nonempty `P`, the set
   contains `1` (all-edges graph is in `P`, `μ_1 = 1 ≥ a` for `a < 1`), so it is nonempty, and it is
   bounded below by `0`; both are recorded as sorry'd theorems, so `sInf` is the true infimum for the
   hypotheses of the main theorem. `a` ranges over `0 < a < 1` in the text; the two values used,
   `1 - ε` and `ε` with `0 < ε < 1/2`, lie in that range.
5. Nontrivial: not empty and not the whole space, as in the text.
6. `log` is `Real.log` (natural). Arguments: `(n : ℝ) ≥ 2 > 0` and `1/(2ε) > 1 > 0`; denominator
   `(log n)^2 > 0` as `n ≥ 2`. The `n ≥ 2` hypothesis is kept; `2^19` is a real power of a natural
   exponent (no `rpow`). Division is by a nonzero quantity, so no `x/0 = 0` issue.
7. `IsGraphProperty` is separate from increasing/nontrivial, as in the text; the theorem takes all three.
-/

-- ===== reader C: runs/2026-12-02T0428Z/O/threshold/C/reading.lean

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
