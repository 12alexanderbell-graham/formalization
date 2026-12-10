import Mathlib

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
