import Mathlib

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
