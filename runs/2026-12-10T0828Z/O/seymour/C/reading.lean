import Mathlib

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
