import Mathlib

/-!
Reader C, family `congruence` (O86): finite congruence lattices.

Finite algebras, congruence lattices, representability, L-colored complete graphs,
admissible placements, Gamma_S, a_S, and the graph criterion (Theorem 2.2, which is the first
sentence of Theorem 1.1(i)). Parts (ii)-(iv) of Theorem 1.1 are not formalized.
-/

namespace ReaderC

open scoped Classical

/-- A finite algebra: a nonempty finite carrier `A`, a finite index set `ι` of operations,
each with a finite arity `ar i`, and an operation `op i : A^(ar i) -> A`. -/
structure FinAlg where
  A : Type
  ne : Nonempty A
  fin : Finite A
  ι : Type
  fι : Finite ι
  ar : ι → ℕ
  op : (i : ι) → (Fin (ar i) → A) → A

/-- A congruence on a finite algebra: an equivalence relation (a `Setoid`) compatible with every
operation: if `x j` and `y j` are related for each argument `j`, the results are related.
For arity zero the hypothesis is vacuous, so the condition is reflexivity only. -/
def IsCongruence (X : FinAlg) (θ : Setoid X.A) : Prop :=
  ∀ i : X.ι, ∀ x y : Fin (X.ar i) → X.A,
    (∀ j, θ.r (x j) (y j)) → θ.r (X.op i x) (X.op i y)

/-- The congruence lattice `Con(A)` as the subtype of congruences of `Setoid A`, ordered by
inclusion of relations (the order on `Setoid`). -/
abbrev ConSet (X : FinAlg) : Type :=
  {θ : Setoid X.A // IsCongruence X θ}

/-- `R(L)`: the partially ordered set `L` is order-isomorphic to the full congruence lattice
of some finite algebra. An order isomorphism between lattices is a lattice isomorphism, and the
representation is onto the entire congruence lattice. -/
def Representable (L : Type) [PartialOrder L] : Prop :=
  ∃ X : FinAlg, Nonempty (L ≃o ConSet X)

/-- An `L`-colored complete graph has an edge-label function `d : V -> V -> L`, symmetric, with
`d p p = 0` (the bottom element). Loops are included among its edges. -/
def IsLColored {V : Type} {L : Type} [PartialOrder L] [OrderBot L] (d : V → V → L) : Prop :=
  (∀ p q, d p q = d q p) ∧ ∀ p, d p p = ⊥

/-- A placement `f : V -> V'` between colored graphs is admissible when
`d' (f p) (f q) <= d p q` for all `p, q`. -/
def Admissible {V V' : Type} {L : Type} [PartialOrder L]
    (d : V → V → L) (d' : V' → V' → L) (f : V → V') : Prop :=
  ∀ p q, d' (f p) (f q) ≤ d p q

/-- The marked-adjacency relation `Gamma_S` on `V`, for a set `S` of unordered pairs of `V`
(elements of `Sym2 V`): `x` and `y` are adjacent when `{x, y} = {f p, f q}` for some pair
`{p, q}` in `S` and some admissible placement `f : V -> V` of `(V, d)` into itself. The relation is
symmetric by construction; collapsed pairs `x = y` are allowed. -/
def Gamma {V : Type} {L : Type} [PartialOrder L] (d : V → V → L) (S : Set (Sym2 V)) (x y : V) : Prop :=
  ∃ p q : V, s(p, q) ∈ S ∧ ∃ f : V → V, Admissible d d f ∧
    ((x = f p ∧ y = f q) ∨ (x = f q ∧ y = f p))

/-- `a_S = join of d(p, q) over the pairs {p, q} in S`. Computed as a finite supremum over
ordered pairs `(p, q)` with `s(p, q) ∈ S`. For nonempty `S` the finset is nonempty, so the
result is the genuine join and not the empty-supremum value `bottom`. -/
noncomputable def aS {V : Type} [Fintype V] {L : Type} [Lattice L] [OrderBot L]
    (d : V → V → L) (S : Set (Sym2 V)) : L :=
  ((Finset.univ : Finset (V × V)).filter (fun pq => s(pq.1, pq.2) ∈ S)).sup
    (fun pq => d pq.1 pq.2)

/-- Graph criterion, condition (i): `d p q ≠ 0` for `p ≠ q`, and the triangle inequality
`d p q <= d p u ⊔ d u q` for all `p, q, u`. -/
def CondI {V : Type} {L : Type} [Lattice L] [OrderBot L] (d : V → V → L) : Prop :=
  (∀ p q, p ≠ q → d p q ≠ ⊥) ∧ ∀ p q u, d p q ≤ d p u ⊔ d u q

/-- Graph criterion, condition (ii): whenever `a ≰ b` in `L`, some pair `p, q` has
`d p q ≤ a` and `d p q ≰ b`. -/
def CondII {V : Type} {L : Type} [Lattice L] [OrderBot L] (d : V → V → L) : Prop :=
  ∀ a b : L, ¬ a ≤ b → ∃ p q : V, d p q ≤ a ∧ ¬ d p q ≤ b

/-- Graph criterion, condition (iii): for every nonempty edge set `S`, vertices `p, q` with
`d p q <= a_S` lie in the same connected component of `Gamma_S`, i.e. `ReflTransGen` of the
symmetric adjacency. -/
def CondIII {V : Type} [Fintype V] {L : Type} [Lattice L] [OrderBot L] (d : V → V → L) : Prop :=
  ∀ S : Set (Sym2 V), S.Nonempty → ∀ p q : V,
    d p q ≤ aS d S → Relation.ReflTransGen (Gamma d S) p q

/-- Theorem 2.2 (the graph criterion), which is the first sentence of Theorem 1.1(i):
a finite nonempty lattice `L` (with least element) is representable if and only if there is an
`L`-colored complete graph on a finite nonempty vertex set satisfying (i), (ii), (iii). -/
theorem reading_graph_criterion (L : Type) [Lattice L] [OrderBot L] [Fintype L] [Nonempty L] :
    Representable L ↔
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (d : V → V → L),
        IsLColored d ∧ CondI d ∧ CondII d ∧ CondIII d := sorry

/-
## Comment block: ambiguities and choices

1. Finite algebra: nonempty finite carrier, finitely many operations (finite index type) of finite
   arity (`ar i : ℕ`), each operation a total function `(Fin (ar i) -> A) -> A`. The list may be
   empty; arity zero gives constants. Carrier `A` is a `Type` with `Nonempty` and `Finite`.
2. Congruence lattice: the congruences are `Setoid` values (equivalence relations) compatible with
   each operation. `ConSet X` is the subtype, with the order inherited from `Setoid` (inclusion of
   relations), which is a complete lattice in Mathlib. The full congruence lattice is the whole set,
   so no sublattice embedding is allowed: representation is an order isomorphism `L ≃o ConSet X`.
3. `R(L)` is `Representable`: `L` (a `PartialOrder`, in the theorem a `Lattice`) is order isomorphic to
   the congruence lattice of some finite algebra. Order isomorphism of lattices equals lattice
   isomorphism.
4. The theorem quantifies over `L : Type` with `Lattice`, `OrderBot`, `Fintype`, `Nonempty`; `Fintype`
   gives the finite lattice. The bottom element is written `⊥` and the text's `0`.
5. L-colored complete graph: vertex type `V` is `Fintype` and `Nonempty` in the existential, loops are
   included, `d p p = ⊥`, and `d` is symmetric. The text's "finite nonempty vertex set" is this.
6. Admissible placement: text says a placement into another graph `(A', d')` is a map `f : A -> A'` and
   admissible if `d'(f p, f q) <= d p q` for all `p, q`. Implemented as `Admissible d d' f`.
7. Gamma_S: the text's "f : A -> A admissible" fixes the target to `(A, d)`, so `Gamma` uses
   `Admissible d d f`. Marked adjacencies are the unordered pairs `{f p, f q}` with `{p, q}` in `S` and
   `f` admissible. Adjacency is stated as an explicit disjunction so it is symmetric. The text's
   "Collapsed pairs are allowed and do not affect connectivity" is respected: `ReflTransGen` includes
   reflexivity, and loops `x = y` impose no edge.
8. Connected component: the text says "lie in the same connected component of Gamma_S". Since the
   adjacency is symmetric, "same connected component" is `Relation.ReflTransGen`. The `Gamma` is not a
   `SimpleGraph` (SimpleGraph forbids loops, and collapsed pairs are allowed).
9. Edge sets: `S` is a `Set (Sym2 V)`, i.e. a set of unordered pairs including loops `Sym2.mk (p, p)`. "For
   a nonempty set S of edges" is `S.Nonempty` in `CondIII`.
10. a_S: the text's join `bigvee over {p,q} in S of d(p,q)`. Implemented as a `Finset.sup` over
    ordered pairs `(p, q)` with `s(p, q) ∈ S`, which is the same join because `d` is symmetric
    (every unordered pair appears as some ordered pair). `Finset.sup` needs `OrderBot`, which is present.
    Junk value: over an empty finset `Finset.sup` gives `⊥`, the empty join; `CondIII` only uses nonempty
    `S`, so for nonempty `S` the finset is nonempty and no junk value is produced.
11. Condition (i): text says "If p ≠ q, then d(p,q) ≠ 0, and d(p,q) ≤ d(p,u) ∨ d(u,q) for p, q, u in A".
    The inequality is stated for all `p, q, u` as in the text. `∨` is `⊔`.
12. Condition (ii): text says "Whenever a ≰ b in L, there are vertices p, q with d(p,q) ≤ a and
    d(p,q) ≰ b." Implemented directly.
13. Condition (iii): "For every nonempty edge set S, vertices p, q satisfying d(p,q) ≤ a_S lie in the same
    connected component of Gamma_S." Implemented directly with `Relation.ReflTransGen`.
14. "For each fixed |A|, these conditions involve only lattice inequalities": not formalized (the text's
    remark on finiteness of the criterion). Parts (ii)-(iv) of Theorem 1.1 are not formalized: the
    undecidability claims (ii) and (iv) and the minimum-cardinality claim (iii) are out of scope.
15. Finite lattice: `Fintype L` and `Nonempty L` are in the theorem. `OrderBot` gives the least element `0`.
16. Universe: all types live in `Type`. No `sSup`/`sInf` appears, so no empty-set junk values from
    infinitary lattice operations occur; the only supremum is the finite one in `aS`.
-/

end ReaderC
