import Mathlib

/-! # Target O, O44 corollaries: the three blind readings of run 2026-12-10T0828Z (brief BRIEF_O44_COROLLARIES.md), concatenated unchanged apart from the repeated `import Mathlib` lines. -/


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


namespace ReaderB

open Finset Classical

/-- An oriented graph: arc relation `adj u v` meaning `u → v`; no loops, no opposite arcs
(asymmetry implies irreflexivity too, but we state both as the text does). Multiple arcs
cannot occur for a relation. -/
structure Oriented (V : Type) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v
  no_opposite : ∀ u v, adj u v → ¬ adj v u

variable {V : Type} [Fintype V]

noncomputable def N1p (D : Oriented V) (v : V) : Finset V := univ.filter (fun u => D.adj v u)
noncomputable def N1m (D : Oriented V) (v : V) : Finset V := univ.filter (fun u => D.adj u v)
noncomputable def N2p (D : Oriented V) (v : V) : Finset V :=
  univ.filter (fun w => w ∉ ({v} ∪ N1p D v : Finset V) ∧ ∃ u, D.adj v u ∧ D.adj u w)

noncomputable def dp (D : Oriented V) (v : V) : ℕ := (N1p D v).card
noncomputable def dm (D : Oriented V) (v : V) : ℕ := (N1m D v).card

/-- δ^+ and δ^- : minimum over the (nonempty) vertex set. -/
noncomputable def deltaP (D : Oriented V) [Nonempty V] : ℕ := univ.inf' univ_nonempty (dp D)
noncomputable def deltaM (D : Oriented V) [Nonempty V] : ℕ := univ.inf' univ_nonempty (dm D)

noncomputable def Z (D : Oriented V) (v : V) : Finset V :=
  univ \ ({v} ∪ N1p D v ∪ N1m D v)

/-- A directed 3-cycle: a → b → c → a. -/
def HasDirected3Cycle (D : Oriented V) : Prop :=
  ∃ a b c, D.adj a b ∧ D.adj b c ∧ D.adj c a

/-- A directed cycle of length `k ≥ 1`: pairwise distinct vertices `f 0,…,f (k-1)` with
`f i → f (i+1 mod k)`. -/
def HasDirectedCycleOfLength (D : Oriented V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ f : ℕ → V, (∀ i < k, ∀ j < k, f i = f j → i = j) ∧
    ∀ i < k, D.adj (f i) (f ((i + 1) % k))

/-- Directed girth exactly four: a directed cycle of length 4 exists and none of length 1,2,3. -/
def DirectedGirthFour (D : Oriented V) : Prop :=
  HasDirectedCycleOfLength D 4 ∧ ∀ k, 1 ≤ k → k < 4 → ¬ HasDirectedCycleOfLength D k

theorem reading_thm_main (D : Oriented V) [Nonempty V] :
    ∃ v, (N1p D v).card ≤ (N2p D v).card := sorry

/-- Weighted sum over a set. -/
noncomputable def wsum (η : V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, η x

theorem reading_weighted_i (D : Oriented V) [Nonempty V]
    (η : V → ℝ) (hη : ∀ x, 0 ≤ η x) :
    ∃ v, wsum η (N1p D v) ≤ wsum η (N2p D v) := sorry

theorem reading_weighted_ii (D : Oriented V) [Nonempty V] :
    ∃ η : V → ℝ, (∀ x, 0 ≤ η x) ∧ ∑ x, η x = 1 ∧
      ∀ v, wsum η (N1p D v) ≤ wsum η (N2p D v) := sorry

/-- Arc weighting `w` (only its values on arcs matter), extended by zero off the arcs. -/
noncomputable def wext (D : Oriented V) (w : V → V → ℝ) (u s : V) : ℝ :=
  if D.adj u s then w u s else 0

/-- β_v^w(s) = max ({0} ∪ {w(us) - w(vs) : v → u → s}). -/
noncomputable def beta (D : Oriented V) (w : V → V → ℝ) (v s : V) : ℝ :=
  (insert (0 : ℝ) ((univ.filter (fun u => D.adj v u ∧ D.adj u s)).image
      (fun u => wext D w u s - wext D w v s))).max' (Finset.insert_nonempty _ _)

theorem reading_weighted_iii (D : Oriented V) [Nonempty V]
    (w : V → V → ℝ) (hw : ∀ u s, D.adj u s → 0 ≤ w u s) :
    ∃ v, ∑ u ∈ N1p D v, wext D w v u ≤ ∑ s, beta D w v s := sorry

theorem reading_cycles_i (D : Oriented V) [Nonempty V] (h : ¬ HasDirected3Cycle D) :
    ∃ v, dp D v ≤ (Z D v).card ∧ 2 * dp D v + dm D v ≤ Fintype.card V - 1 := sorry

theorem reading_cycles_ii (D : Oriented V) [Nonempty V]
    (hp : (Fintype.card V : ℝ) / 3 ≤ (deltaP D : ℝ))
    (hm : (Fintype.card V : ℝ) / 3 ≤ (deltaM D : ℝ)) :
    HasDirected3Cycle D := sorry

theorem reading_cycles_iii (D : Oriented V) [Nonempty V] (r : ℕ) (hr : 1 ≤ r)
    (hreg : ∀ v, dp D v = r ∧ dm D v = r) (hg : DirectedGirthFour D) :
    3 * r + 1 ≤ Fintype.card V := sorry

/-
Ambiguities and choices.
* Encoding: a structure with a relation `adj`, irreflexive and asymmetric; multiple arcs are
  impossible for a relation. Vertex type `V` is any `Fintype`, `Nonempty` as an instance
  argument; no further hypotheses. Decidability is classical.
* N2p exactly as text: w ∉ {v} ∪ N1+(v) and some u with v→u→w; each vertex counted once (Finset).
* Cycle (i): `Fintype.card V - 1` is ℕ subtraction but card ≥ 1 (Nonempty), so no junk value.
  Item (i) is stated with `2*d+ + d- ≤ n-1`, the same as `n-1 ≥ 2d+ + d-`.
* (ii): compared in ℝ with n/3 (real division, no floor junk). Since degrees are integers this
  equals the text's ceil(n/3) threshold, including the endpoint when 3 | n. δ^± is `inf'` over
  the nonempty vertex set, so no empty-min junk.
* Directed cycle: simple closed directed walk of length k ≥ 1 with distinct vertices
  (indices mod k). In an oriented graph k=1,2 do not occur anyway. Girth exactly four means a
  4-cycle exists and no cycle of length 1,2,3 (shortest has length 4). Equivalent to the text
  since any directed cycle contains a simple one.
* (iii) of cycles: r ≥ 1 as ℕ, degrees equal r (ℕ), conclusion 3r+1 ≤ n, no subtraction.
* Weights: η : V → ℝ with η ≥ 0 hypothesis. Item (ii) existential ∃ η, nonneg, sum 1, ∀ v.
* Weighted (iii): w is given as V → V → ℝ, nonneg required only on arcs (the text's function on
  arcs); `wext` sets value 0 off arcs, so values of w off arcs are irrelevant. β's max is over
  `insert 0 (image ...)`, a nonempty finset, so `max'` has no junk. The set of two-step paths is
  determined by `adj` only, not by weights: a zero-weight arc is still an arc. RHS sum
  over u ∈ N1+(v) of w(vu), written via `wext` (equal to w on arcs).
-/

end ReaderB


/-!
Blind reading of target O44 (Seymour's second neighborhood conjecture), the statements
`thm:main`, `cor:weighted-forms`, and `cor:directed-cycle-consequences`, written from
`intro.tex`, `weighted.tex`, `cycles.tex` only.
-/

open Classical

noncomputable section

namespace ReaderC

/-- An oriented graph on a vertex type `V`: `adj v u` means the arc `v → u`.
Loopless and no pair of opposite arcs. The vertex type is any type; finiteness and
nonemptiness are hypotheses of the theorems, as in the text. -/
structure OrientedGraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v
  no_opposite : ∀ u v, adj u v → ¬ adj v u

variable {V : Type*}

/-- `N_1^+(v) = {u : v → u}`. -/
def outN1 [Fintype V] (D : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => D.adj v u)

/-- `N_1^-(v) = {u : u → v}`. -/
def inN1 [Fintype V] (D : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => D.adj u v)

/-- `N_2^+(v) = {w ∉ {v} ∪ N_1^+(v) : there is u with v → u → w}`. -/
def outN2 [Fintype V] (D : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ v ∧ ¬ D.adj v w ∧ ∃ u, D.adj v u ∧ D.adj u w)

/-- `d^+(v) = |N_1^+(v)|`. -/
def outDeg [Fintype V] (D : OrientedGraph V) (v : V) : ℕ := (outN1 D v).card

/-- `d^-(v) = |N_1^-(v)|`. -/
def inDeg [Fintype V] (D : OrientedGraph V) (v : V) : ℕ := (inN1 D v).card

/-- `δ^+(D) = min_x d^+(x)`, the minimum over the (nonempty) vertex set, as a sInf of
a nonempty set of naturals. -/
def deltaOut [Fintype V] (D : OrientedGraph V) : ℕ :=
  sInf (Set.range fun x : V => outDeg D x)

/-- `δ^-(D) = min_x d^-(x)`. -/
def deltaIn [Fintype V] (D : OrientedGraph V) : ℕ :=
  sInf (Set.range fun x : V => inDeg D x)

/-- `Z(v) = V \ ({v} ∪ N_1^+(v) ∪ N_1^-(v))`, the non-neighbours of `v` other than `v`. -/
def Z [Fintype V] (D : OrientedGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ v ∧ ¬ D.adj v w ∧ ¬ D.adj w v)

/-- A directed 3-cycle: three distinct vertices `a → b → c → a`. -/
def HasDirected3Cycle (D : OrientedGraph V) : Prop :=
  ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ D.adj a b ∧ D.adj b c ∧ D.adj c a

/-- A simple directed cycle of length `k`: `k ≥ 1` pairwise distinct vertices
`c 0 → c 1 → ⋯ → c (k-1) → c 0` (the successor of `i` is `finRotate k i`, which is `i + 1`
mod `k`). For an oriented graph, lengths 1 and 2 never occur, since they would need a loop
or a pair of opposite arcs. -/
def HasDirectedCycleLen (D : OrientedGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∃ c : Fin k → V, Function.Injective c ∧
    ∀ i : Fin k, D.adj (c i) (c (finRotate k i))

/-- Arc weighting `w : A(D) → ℝ`, as a function on the subtype of arcs. -/
abbrev ArcWeight (D : OrientedGraph V) := {p : V × V // D.adj p.1 p.2}

/-- Extension of an arc weighting by zero off the arc set: `w(vs) = 0` when `vs ∉ A(D)`. -/
noncomputable def wExt (D : OrientedGraph V) (w : ArcWeight D → ℝ) (v s : V) : ℝ :=
  if h : D.adj v s then w ⟨(v, s), h⟩ else 0

/-- `β_v^w(s) = max({0} ∪ {w(us) - w(vs) : v → u → s})`, a max over a finite set
that contains 0, so the `max'` is taken over a nonempty finset. -/
noncomputable def beta [Fintype V] (D : OrientedGraph V) (w : ArcWeight D → ℝ) (v s : V) : ℝ :=
  (insert (0 : ℝ)
    ((Finset.univ.filter (fun u => D.adj v u ∧ D.adj u s)).image
      (fun u => wExt D w u s - wExt D w v s))).max' (Finset.insert_nonempty _ _)

/-! ### Theorem thm:main -/

/-- Every nonempty finite oriented graph has a vertex `v` with `|N_1^+(v)| ≤ |N_2^+(v)|`. -/
theorem reading_thm_main [Fintype V] [Nonempty V] (D : OrientedGraph V) :
    ∃ v : V, (outN1 D v).card ≤ (outN2 D v).card := by
  sorry

/-! ### Corollary cor:weighted-forms

Vertex weightings `η : V → ℝ` with `η ≥ 0`, and `η(S) = ∑_{x ∈ S} η x`. -/

/-- (i) For every vertex weighting there is a vertex `v` with `η(N_1^+(v)) ≤ η(N_2^+(v))`. -/
theorem reading_weighted_i [Fintype V] [Nonempty V] (D : OrientedGraph V) :
    ∀ η : V → ℝ, (∀ x, 0 ≤ η x) →
      ∃ v : V, ∑ x ∈ outN1 D v, η x ≤ ∑ x ∈ outN2 D v, η x := by
  sorry

/-- (ii) There is a vertex weighting of total mass one for which every vertex `v` satisfies
`η(N_1^+(v)) ≤ η(N_2^+(v))`. -/
theorem reading_weighted_ii [Fintype V] [Nonempty V] (D : OrientedGraph V) :
    ∃ η : V → ℝ, (∀ x, 0 ≤ η x) ∧ ∑ x, η x = 1 ∧
      ∀ v : V, ∑ x ∈ outN1 D v, η x ≤ ∑ x ∈ outN2 D v, η x := by
  sorry

/-- (iii) For every arc weighting `w : A(D) → [0, ∞)` (extended by zero off the arcs) there is
a vertex `v` with `∑_s β_v^w(s) ≥ ∑_{u ∈ N_1^+(v)} w(vu)`. -/
theorem reading_weighted_iii [Fintype V] [Nonempty V] (D : OrientedGraph V) :
    ∀ w : ArcWeight D → ℝ, (∀ a, 0 ≤ w a) →
      ∃ v : V, ∑ s : V, beta D w v s ≥ ∑ u ∈ outN1 D v, wExt D w v u := by
  sorry

/-! ### Corollary cor:directed-cycle-consequences -/

/-- (i) If `D` has no directed 3-cycle, some vertex `v` satisfies `d^+(v) ≤ |Z(v)|` and
`n - 1 ≥ 2 d^+(v) + d^-(v)`. The subtraction `n - 1` is safe: `Nonempty V` gives `n ≥ 1`. -/
theorem reading_cycles_i [Fintype V] [Nonempty V] (D : OrientedGraph V)
    (hno : ¬ HasDirected3Cycle D) :
    ∃ v : V, outDeg D v ≤ (Z D v).card ∧
      Fintype.card V - 1 ≥ 2 * outDeg D v + inDeg D v := by
  sorry

/-- (ii) If `δ^+(D) ≥ n/3` and `δ^-(D) ≥ n/3`, then `D` contains a directed 3-cycle.
The comparison is in `ℝ`: for natural `δ` and `n`, `δ ≥ n/3` in `ℝ` is the same as
`δ ≥ ⌈n/3⌉` in `ℕ`, which is the text's integer threshold. -/
theorem reading_cycles_ii [Fintype V] [Nonempty V] (D : OrientedGraph V)
    (hout : (Fintype.card V : ℝ) / 3 ≤ (deltaOut D : ℝ))
    (hin : (Fintype.card V : ℝ) / 3 ≤ (deltaIn D : ℝ)) :
    HasDirected3Cycle D := by
  sorry

/-- (iii) If `r ≥ 1`, `d^+(v) = d^-(v) = r` for every vertex, and the directed girth is
exactly four (the least length of a directed cycle is 4), then `n ≥ 3r + 1`. -/
theorem reading_cycles_iii [Fintype V] [Nonempty V] (D : OrientedGraph V)
    (r : ℕ) (hr : 1 ≤ r) (hdeg : ∀ v : V, outDeg D v = r ∧ inDeg D v = r)
    (hgirth : IsLeast {k : ℕ | HasDirectedCycleLen D k} 4) :
    3 * r + 1 ≤ Fintype.card V := by
  sorry

/-! ### Ambiguities and choices

* Graphs: `OrientedGraph V` is a relation `adj` on an arbitrary type `V` with loopless and
  no-opposite-arcs fields. Finiteness is `[Fintype V]` and nonemptiness is `[Nonempty V]`,
  as hypotheses of each theorem. No vertex type is fixed. Multiple arcs cannot occur in a
  relation, which matches "no multiple arcs".
* `N_1^±` and `N_2^+` are finsets, so each vertex is counted once, as the text says.
  `N_2^+(v)` excludes `v` and `N_1^+(v)` and requires a two-step path `v → u → w`, with
  the `u` quantified over all of `V`. The exclusions are the text's `w ∉ {v} ∪ N_1^+(v)`,
  so each vertex is counted once.
* Thm main: stated exactly as `∃ v, |N_1^+ v| ≤ |N_2^+ v|` in `ℕ`. No subtraction or division.
* Weights: `η : V → ℝ` with `0 ≤ η x`. Sums over finsets. The real numbers are used
  because the text speaks of nonnegative real weightings. In (ii) the total mass is
  `∑ x, η x = 1`, and the text remarks that entries need not be positive, so no positivity
  hypothesis is added.
* Arc weighting (iii): modelled as a function on the subtype of arcs,
  `ArcWeight D = {p : V × V // D.adj p.1 p.2}`, with nonnegativity only on arcs. The
  extension `wExt` is zero off the arcs, and it is zero by the `if` test, so an arc of
  weight zero is still an arc (the `if` tests adjacency, not weight). `beta` is
  `max` of the finset `insert 0 (image ...)`. Its `max'` is over a nonempty finset, so no
  `sSup` on an empty set and no junk value. The `u` in `v → u → s` ranges over all of
  `V`, via `D.adj v u ∧ D.adj u s`. The right-hand sum uses `wExt D w v u` for `u ∈ N_1^+(v)`,
  which is the arc weight since `u` is an out-neighbour.
* Cycles: `N_1^-`, `d^±`, `Z(v)`, `Z(v)` excludes `v`, `N_1^+(v)` and `N_1^-(v)`, as the
  text says. `Z(v)` is a finset, so no subtraction.
* Directed 3-cycle: three pairwise distinct vertices `a → b → c → a`. Distinctness is
  redundant here, since the graph is loopless, but it is kept for literalness.
* Directed cycle of length `k`: a simple cycle, with an injective map `Fin k → V` and
  successor `finRotate k`. The condition `0 < k` is needed because for `k = 0` the empty
  map satisfies the rest vacuously. Lengths 1 and 2 cannot occur in an oriented graph, so
  "length ≥ 2" is automatic and no separate clause is needed.
* Directed girth exactly four: `IsLeast {k | HasDirectedCycleLen D k} 4`, meaning the least
  directed cycle length is 4 and such a cycle exists. Using `IsLeast` avoids the junk value
  of `sInf ∅`.
* δ^±: `deltaOut`/`deltaIn` are `sInf` of the range of the degree function. The vertex type
  is nonempty, so the range is nonempty and `sInf` is the minimum. In (ii) the hypothesis is
  `(n : ℝ)/3 ≤ (δ : ℝ)`, with the real division `n/3`. I compare in `ℝ`, not `ℕ` (where
  `n/3` would floor), and `ℝ` and `ℚ` give the same truth values here. The text says the
  integer thresholds are `⌈n/3⌉`, and that is equivalent to `δ ≥ n/3` for natural `δ`.
  Subtraction: none in (ii). In (i), `n - 1` is ℕ subtraction, safe because `n ≥ 1`.
* (iii) conclusion `3 * r + 1 ≤ n` is literal: it is the text's `n ≥ 3r + 1`, with no subtraction.
* The text's "d^+(v) = d^-(v) = r for every vertex" is `∀ v, outDeg = r ∧ inDeg = r`.
* Sanity of the junk-value checks: no ℕ subtraction other than `n - 1` (safe), no division
  other than `n/3` in ℝ, no `sSup`/`max` over an empty set (`beta` and `deltaOut`/`deltaIn`
  are over nonempty sets), and casts are only ℕ → ℝ for degrees and `n`.
-/

end ReaderC

end
