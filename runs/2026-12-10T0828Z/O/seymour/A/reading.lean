import Mathlib

/-!
Blind reading A of O44 ("A proof of Seymour's second neighborhood conjecture"):
Theorem thm:main (intro.tex), Corollary cor:weighted-forms (weighted.tex),
Corollary cor:directed-cycle-consequences (cycles.tex).
All definitions below are written from the source excerpts.
-/

namespace ReaderA

open Classical

noncomputable section

/-- An oriented graph on a finite vertex type `V`: an arc relation `adj` (so no multiple arcs by
construction), with no loops and no pair of opposite arcs. Finiteness is `[Fintype V]`,
nonemptiness is `[Nonempty V]`, both supplied at each theorem. -/
structure OrientedGraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v
  no_opposite : ∀ u v, adj u v → ¬ adj v u

variable {V : Type*} [Fintype V]

/-- `N_1^+(v) = {u : v → u}`. -/
def out1 (G : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.adj v u)

/-- `N_2^+(v) = {w ∉ {v} ∪ N_1^+(v) : ∃ u, v → u → w}` (each vertex counted once: a Finset). -/
def out2 (G : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => w ∉ insert v (out1 G v) ∧ ∃ u, G.adj v u ∧ G.adj u w)

/-- `N_1^-(v) = {u : u → v}`. -/
def in1 (G : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.adj u v)

/-! ### Theorem thm:main -/

/-- Every nonempty finite oriented graph has a vertex `v` with `|N_1^+(v)| ≤ |N_2^+(v)|`. -/
theorem reading_thm_main (V : Type*) [Fintype V] [Nonempty V] (G : OrientedGraph V) :
    ∃ v : V, (out1 G v).card ≤ (out2 G v).card := sorry

/-! ### Corollary cor:weighted-forms -/

/-- `η(S) = ∑_{x ∈ S} η(x)`. -/
def wt (η : V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, η x

/-- Item (i): for every nonnegative vertex weighting there is a vertex `v` with
`η(N_1^+(v)) ≤ η(N_2^+(v))`. -/
theorem reading_weighted_i (V : Type*) [Fintype V] [Nonempty V] (G : OrientedGraph V) :
    ∀ η : V → ℝ, (∀ x, 0 ≤ η x) → ∃ v : V, wt η (out1 G v) ≤ wt η (out2 G v) := sorry

/-- Item (ii): there is a nonnegative vertex weighting of total mass one such that every vertex
satisfies `η(N_1^+(v)) ≤ η(N_2^+(v))`. -/
theorem reading_weighted_ii (V : Type*) [Fintype V] [Nonempty V] (G : OrientedGraph V) :
    ∃ η : V → ℝ, (∀ x, 0 ≤ η x) ∧ (∑ x, η x) = 1 ∧
      ∀ v : V, wt η (out1 G v) ≤ wt η (out2 G v) := sorry

/-- The arc set `A(D)`, as a subtype of ordered pairs. -/
def Arc (G : OrientedGraph V) : Type _ := {p : V × V // G.adj p.1 p.2}

/-- The extension of an arc weighting `w : A(D) → [0,∞)` by `w(vs) = 0` when `vs ∉ A(D)`. -/
def wExt (G : OrientedGraph V) (w : Arc G → ℝ) (v s : V) : ℝ :=
  if h : G.adj v s then w ⟨(v, s), h⟩ else 0

/-- The finite set `{0} ∪ {w(us) - w(vs) : u ∈ V(D), v → u → s}`. -/
def betaSet (G : OrientedGraph V) (w : Arc G → ℝ) (v s : V) : Finset ℝ :=
  insert 0 ((Finset.univ.filter (fun u => G.adj v u ∧ G.adj u s)).image
    (fun u => wExt G w u s - wExt G w v s))

/-- `β_v^w(s) = max ({0} ∪ {w(us) - w(vs) : u ∈ V(D), v → u → s})`; the set always contains 0,
so the maximum exists (`max'` with the nonemptiness proof, no junk value). Two-step paths are
determined by the arcs (`G.adj`), not by the weights, so a weight-zero arc is still present. -/
def beta (G : OrientedGraph V) (w : Arc G → ℝ) (v s : V) : ℝ :=
  (betaSet G w v s).max' (Finset.insert_nonempty _ _)

/-- Item (iii): for every nonnegative arc weighting there is a vertex `v` with
`∑_{s ∈ V(D)} β_v^w(s) ≥ ∑_{u ∈ N_1^+(v)} w(vu)`. -/
theorem reading_weighted_iii (V : Type*) [Fintype V] [Nonempty V] (G : OrientedGraph V) :
    ∀ w : Arc G → ℝ, (∀ a, 0 ≤ w a) →
      ∃ v : V, (∑ s, beta G w v s) ≥ ∑ u ∈ out1 G v, wExt G w v u := sorry

/-! ### Corollary cor:directed-cycle-consequences -/

/-- `d^+(v) = |N_1^+(v)|`. -/
def dPlus (G : OrientedGraph V) (v : V) : ℕ := (out1 G v).card

/-- `d^-(v) = |N_1^-(v)|`. -/
def dMinus (G : OrientedGraph V) (v : V) : ℕ := (in1 G v).card

/-- `δ^+(D) = min_x d^+(x)` (a genuine minimum over the nonempty vertex set). -/
def deltaPlus [Nonempty V] (G : OrientedGraph V) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (dPlus G)

/-- `δ^-(D) = min_x d^-(x)`. -/
def deltaMinus [Nonempty V] (G : OrientedGraph V) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (dMinus G)

/-- `Z(v) = V(D) \ ({v} ∪ N_1^+(v) ∪ N_1^-(v))`. -/
def Z (G : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ \ (insert v (out1 G v ∪ in1 G v))

/-- A directed 3-cycle: three distinct vertices `a → b → c → a`. (Distinctness is in fact implied
by looplessness and the absence of opposite arcs; it is stated for literalness.) -/
def HasDirected3Cycle (G : OrientedGraph V) : Prop :=
  ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.adj a b ∧ G.adj b c ∧ G.adj c a

/-- A (simple) directed cycle of length `k ≥ 2`: distinct vertices `c 0, …, c (k-1)` with arcs
`c i → c (i+1 mod k)`. -/
def IsDirectedCycleOfLength (G : OrientedGraph V) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ c : Fin k → V, Function.Injective c ∧
    ∀ i : Fin k, G.adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

/-- Directed girth: the length of a shortest directed cycle (`sInf` over ℕ; junk value 0 when
there is no directed cycle, which can never equal 4). -/
def directedGirth (G : OrientedGraph V) : ℕ :=
  sInf {k : ℕ | IsDirectedCycleOfLength G k}

/-- Item (i): with no directed 3-cycle, some vertex has `d^+(v) ≤ |Z(v)|` and
`n - 1 ≥ 2 d^+(v) + d^-(v)`. -/
theorem reading_cycles_i (V : Type*) [Fintype V] [Nonempty V] (G : OrientedGraph V) :
    ¬ HasDirected3Cycle G →
      ∃ v : V, dPlus G v ≤ (Z G v).card ∧
        Fintype.card V - 1 ≥ 2 * dPlus G v + dMinus G v := sorry

/-- Item (ii): if `δ^+(D) ≥ n/3` and `δ^-(D) ≥ n/3` (compared in ℝ), `D` has a directed 3-cycle. -/
theorem reading_cycles_ii (V : Type*) [Fintype V] [Nonempty V] (G : OrientedGraph V) :
    ((deltaPlus G : ℝ) ≥ (Fintype.card V : ℝ) / 3 ∧ (deltaMinus G : ℝ) ≥ (Fintype.card V : ℝ) / 3) →
      HasDirected3Cycle G := sorry

/-- Item (iii): if `r ≥ 1` is an integer, `d^+(v) = d^-(v) = r` for every vertex, and `D` has
directed girth exactly four, then `n ≥ 3r + 1`. -/
theorem reading_cycles_iii (V : Type*) [Fintype V] [Nonempty V] (G : OrientedGraph V) :
    ∀ r : ℕ, 1 ≤ r → (∀ v : V, dPlus G v = r ∧ dMinus G v = r) → directedGirth G = 4 →
      Fintype.card V ≥ 3 * r + 1 := sorry

end

/-!
## Ambiguities and choices

* Oriented graph encoding. `OrientedGraph V` is a relation `adj : V → V → Prop` (a relation
  cannot carry multiple arcs), with fields excluding loops and pairs of opposite arcs. "Finite" is
  `[Fintype V]`, "nonempty" is `[Nonempty V]`; every theorem quantifies over an arbitrary vertex
  type `V` and an arbitrary such graph. The text says "underlying graph need not be complete or
  connected"; no connectivity or degree hypothesis is added. Decidability is classical throughout.

* Neighborhoods. `N_1^+`, `N_1^-`, `N_2^+` are `Finset`s, so each vertex is counted once
  ("regardless of the number of paths reaching it"). `N_2^+(v)` excludes `{v} ∪ N_1^+(v)` exactly as
  written (in an oriented graph `v` cannot be reached in two steps anyway, but the exclusion is kept).
  `n` is `Fintype.card V`.

* thm:main is stated with ℕ cardinalities; no subtraction, division or casts are involved.

* weighted (i), (ii). Weights are `V → ℝ` with an explicit nonnegativity hypothesis (the text's
  codomain `[0,∞)`). Quantifier orders are kept: (i) `∀ η, ∃ v`; (ii) `∃ η, ∀ v`, with total mass
  `∑ x, η x = 1`. "The entries need not all be positive" is a remark (no positivity demanded), not
  a claim, so it is not stated.

* weighted (iii). The arc weighting is a function on the arc subtype `Arc G` (nonnegative), extended
  by zero off the arcs via `wExt` (a `dite` on `G.adj`). β is `Finset.max'` of
  `insert 0 (image …)`, a finite set always containing 0, so the maximum is a true maximum with no
  `sSup`/empty-set junk; it is 0 when there is no two-step path. The two-step-path condition
  `v → u → s` is tested on `G.adj`, never on the weight, so an arc of weight zero is still present
  (the text's final clause). The right-hand side `∑_{u ∈ N_1^+(v)} w(vu)` uses `wExt`, which agrees
  with `w` on these genuine arcs. Remark-sentences ("the maximum is zero if …") are properties of
  the definition, not separate claims.

* cycles: definitions. `d^±(v)` are cardinalities of `N_1^±(v)`; `δ^±` are `Finset.inf'` over
  the nonempty vertex set (a genuine minimum, no junk). `Z(v)` is `univ \ ({v} ∪ N_1^+(v) ∪ N_1^-(v))`.
  A directed 3-cycle is `a → b → c → a` with `a, b, c` distinct (distinctness is implied in an
  oriented graph; stated anyway, harmless).

* cycles (i). The inequality `n - 1 ≥ 2d^+(v) + d^-(v)` is in ℕ. ℕ truncated subtraction is safe
  here: `n ≥ 1` because `V` is nonempty, so `n - 1` is the true value.

* cycles (ii). The hypotheses `δ^+ ≥ n/3`, `δ^- ≥ n/3` are compared in ℝ (casting the naturals),
  which is the text's meaning: the text says the integer thresholds are `δ^± ≥ ⌈n/3⌉`, i.e. real
  division then ceiling, "so this includes the endpoint when 3 divides n". For a natural number d,
  `d ≥ n/3` in ℝ is equivalent to `d ≥ ⌈n/3⌉`. ℕ division (floor) would be wrong: it would weaken the
  hypothesis to `δ ≥ ⌊n/3⌋` and make the claim false (a directed 4-cycle has δ^± = 1 = ⌊4/3⌋ and no
  directed triangle). ℚ would be equivalent to ℝ.

* cycles (iii). `r : ℕ` with `1 ≤ r` ("r ≥ 1 is an integer"; a degree is a natural number, so ℕ is
  the right domain). Regularity: `∀ v, d^+(v) = r ∧ d^-(v) = r`. "Directed girth is the length of a
  shortest directed cycle": a directed cycle of length k is taken to be simple (an injective
  `c : Fin k → V` with arcs `c i → c (i+1 mod k)`) with `k ≥ 2`. In an oriented graph there are no
  loops (length 1) and no 2-cycles, so the lower bound 2 vs 1 changes nothing (k = 0 must be
  excluded, since `Fin 0` would make the condition vacuous). Simple vs closed walks also changes
  nothing for the minimum: a shortest closed directed walk is a simple cycle. Girth is
  `sInf {k | …}` in ℕ; its junk value for an acyclic graph is 0, so `directedGirth G = 4` forces a
  directed cycle of length 4 to exist and none shorter, which is "directed girth exactly four".
  The conclusion `n ≥ 3r + 1` is in ℕ, no subtraction.

* No extra theorems were stated: every clause of the corollaries is covered by the seven theorems.
-/

end ReaderA
