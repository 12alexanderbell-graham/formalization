import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of congruence, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/congruence/A/reading.lean

/-!
# Reader A: O86, finite congruence lattices (graph criterion)

Blind reading of Definition 2.1 (admissible placements, `Γ_S`, `a_S`) and Theorem 2.2
(graph criterion) from `congruence/sources/excerpts.tex`. Theorem 2.2 is exactly the first
sentence of Theorem 1.1 (i). Parts (ii), (iii), (iv) of Theorem 1.1, and the second sentence
of part (i), are not formalized.
-/

namespace ReaderA

/-- A finite algebra: a nonempty finite set together with a finite list (possibly empty)
of total operations of finite nonnegative arity. -/
structure FinAlg where
  /-- The carrier set `A`. -/
  carrier : Type
  [instFintype : Fintype carrier]
  [instNonempty : Nonempty carrier]
  /-- Length of the list of operations. -/
  numOps : ℕ
  /-- Arity of the `i`-th operation (zero allowed: a constant). -/
  arity : Fin numOps → ℕ
  /-- The `i`-th operation, a total map `A^{arity i} → A`. -/
  op : (i : Fin numOps) → (Fin (arity i) → carrier) → carrier

/-- A congruence of the algebra: an equivalence relation compatible with every operation. -/
def IsCongruence (𝔄 : FinAlg) (r : Setoid 𝔄.carrier) : Prop :=
  ∀ (i : Fin 𝔄.numOps) (x y : Fin (𝔄.arity i) → 𝔄.carrier),
    (∀ j, r (x j) (y j)) → r (𝔄.op i x) (𝔄.op i y)

/-- `Con(A)`: the congruences of the algebra, ordered by inclusion (the order inherited
from the lattice of equivalence relations). -/
def Con (𝔄 : FinAlg) : Type := {r : Setoid 𝔄.carrier // IsCongruence 𝔄 r}

instance (𝔄 : FinAlg) : PartialOrder (Con 𝔄) :=
  inferInstanceAs (PartialOrder {r : Setoid 𝔄.carrier // IsCongruence 𝔄 r})

/-- `𝓡(L)`: `L ≅ Con(A)` for some finite algebra `A`. An isomorphism of the underlying
orders is the same thing as a lattice isomorphism. -/
def Representable (L : Type) [Lattice L] : Prop :=
  ∃ 𝔄 : FinAlg, Nonempty (L ≃o Con 𝔄)

/-- An `L`-colored complete graph: a finite nonempty vertex set `A` and a symmetric
`d : A × A → L` with `d(p,p) = 0`. -/
structure ColoredGraph (L : Type) [Lattice L] [OrderBot L] where
  /-- The vertex set `A`. -/
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  [instNonempty : Nonempty V]
  /-- The coloring `d`. -/
  d : V → V → L
  symm : ∀ p q, d p q = d q p
  diag : ∀ p, d p p = ⊥

attribute [instance] ColoredGraph.instFintype ColoredGraph.instDecEq ColoredGraph.instNonempty

variable {L : Type} [Lattice L] [OrderBot L]

/-- A placement `f : A → A'` is admissible if `d'(f p, f q) ≤ d(p, q)` for all `p, q`. -/
def Admissible (G G' : ColoredGraph L) (f : G.V → G'.V) : Prop :=
  ∀ p q : G.V, G'.d (f p) (f q) ≤ G.d p q

/-- `Γ_S`: the undirected graph on `A` whose marked adjacencies are the pairs
`{f p, f q}` with `{p,q} ∈ S` and `f : A → A` admissible. Edges of `(A,d)` are unordered
pairs, loops included (`Sym2 A`). Collapsed pairs `f p = f q` are dropped by
`SimpleGraph.fromRel`, which does not affect connectivity. -/
def Gamma (G : ColoredGraph L) (S : Finset (Sym2 G.V)) : SimpleGraph G.V :=
  SimpleGraph.fromRel fun x y =>
    ∃ p q : G.V, s(p, q) ∈ S ∧ ∃ f : G.V → G.V, Admissible G G f ∧ x = f p ∧ y = f q

/-- `a_S = ⋁_{{p,q} ∈ S} d(p,q)`, computed as a finite join over the ordered pairs `(p,q)`
with `{p,q} ∈ S` (each edge is counted once or twice; `d` is symmetric). -/
def aS (G : ColoredGraph L) (S : Finset (Sym2 G.V)) : L :=
  (Finset.univ.filter fun pq : G.V × G.V => s(pq.1, pq.2) ∈ S).sup fun pq => G.d pq.1 pq.2

/-- Condition (i): distinct vertices have nonzero color, and the ultrametric-type triangle
inequality holds. -/
def CondTriangle (G : ColoredGraph L) : Prop :=
  (∀ p q : G.V, p ≠ q → G.d p q ≠ ⊥) ∧
  (∀ p q u : G.V, G.d p q ≤ G.d p u ⊔ G.d u q)

/-- Condition (ii): whenever `a ≰ b` there are vertices `p, q` with `d(p,q) ≤ a` and
`d(p,q) ≰ b`. -/
def CondReflection (G : ColoredGraph L) : Prop :=
  ∀ a b : L, ¬ a ≤ b → ∃ p q : G.V, G.d p q ≤ a ∧ ¬ G.d p q ≤ b

/-- Condition (iii): for every nonempty edge set `S`, vertices `p, q` with `d(p,q) ≤ a_S`
lie in the same connected component of `Γ_S`. -/
def CondConnectivity (G : ColoredGraph L) : Prop :=
  ∀ S : Finset (Sym2 G.V), S.Nonempty →
    ∀ p q : G.V, G.d p q ≤ aS G S → (Gamma G S).Reachable p q

/-- Theorem 2.2 (graph criterion) = first sentence of Theorem 1.1 (i): a finite nonempty
lattice `L` is the full congruence lattice of a finite algebra iff some `L`-colored
complete graph satisfies (i), (ii), (iii). -/
theorem reading_theorem_2_2 [Fintype L] :
    Representable L ↔
      ∃ G : ColoredGraph L, CondTriangle G ∧ CondReflection G ∧ CondConnectivity G := sorry

/-
Ambiguities and choices.

* Finite algebra. Carrier: a `Type` with `Fintype` and `Nonempty`. "Finite list of
  operations" is a length `numOps` and, for each index in `Fin numOps`, an arity in `ℕ`
  (zero allowed) and a total function `(Fin arity → A) → A`. The list may be empty
  (`numOps = 0`). Repetitions in the list are allowed, as in a list. The carrier lives in
  `Type` (universe 0); any finite set is in bijection with some `Fin m`, so nothing is lost.
* Congruence: a Mathlib `Setoid` (equivalence relation) compatible with each operation,
  coordinatewise. For arity zero the compatibility condition reads `r c c`, which is
  automatic, matching "imposes no additional condition".
* `Con(A)` and "≅". `Con A` is the subtype of `Setoid A`, ordered by inclusion of relations.
  I use an order isomorphism `L ≃o Con 𝔄` rather than constructing the lattice structure
  on `Con A`: a bijection preserving and reflecting order between lattices preserves meets
  and joins, so order isomorphism = lattice isomorphism, and it requires no proof inside
  a definition. "Onto the entire congruence lattice" is honored: `≃o` is a bijection onto
  all of `Con 𝔄`, not an embedding into a sublattice.
* "Finite nonempty lattice": `[Lattice L] [Fintype L]`, plus `[OrderBot L]` for the least
  element `0` used in Section 2. A finite nonempty lattice always has a unique least
  element, and `OrderBot` is a subsingleton structure, so this assumption only names `0`
  (and implies nonemptiness). `Representable` itself needs only `[Lattice L]`.
* `L`-colored complete graph: finite nonempty vertex type `V` with `DecidableEq` (needed
  to form `Finset (Sym2 V)` filters; harmless since `V` is finite), `d : V → V → L`
  symmetric with `d p p = ⊥`. Loops are edges: edges are elements of `Sym2 V`, including
  diagonal `s(p,p)`.
* Placement / admissible: defined between two possibly different colored graphs, as in the
  text; `Γ_S` uses self-placements `f : A → A`.
* `Γ_S`: "undirected graph whose marked adjacencies are the pairs {f(p), f(q)}". Encoded as
  `SimpleGraph.fromRel` of the relation "x = f p and y = f q for some {p,q} ∈ S and some
  admissible f"; `fromRel` symmetrizes and drops `x = y`. The text says collapsed pairs are
  allowed and do not affect connectivity, so dropping them is faithful. "Same connected
  component" = `SimpleGraph.Reachable`.
* `S` ranges over nonempty finite sets of edges (`Finset (Sym2 V)`, all edge sets are finite
  since `V` is). Membership `{p,q} ∈ S` is `s(p,q) ∈ S`.
* `a_S`: the join over `S` of the colors. To avoid lifting `d` to `Sym2` (which needs the
  symmetry proof inside a definition), it is the `Finset.sup` over ordered pairs `(p,q)`
  with `s(p,q) ∈ S`; by symmetry of `d` this is the same join. Junk check: `Finset.sup`
  of an empty family is `⊥`, but condition (iii) only uses nonempty `S`, for which the
  family is nonempty and `Finset.sup` is the honest join.
* Condition (i) is read as two clauses: `p ≠ q → d(p,q) ≠ 0`, and the triangle inequality
  for all `p, q, u` (not only distinct ones); the display's quantifier `(p,q,u ∈ A)` is
  outside the "if p ≠ q" clause in my reading. (For `p = q` it is trivial anyway, since
  `d p p = ⊥`.)
* Condition (ii): `a ≰ b` written `¬ a ≤ b`.
* Theorem 2.2 is stated for `L` the finite nonempty lattice of Section 2. It is the first
  sentence of Theorem 1.1 (i) ("representable iff it satisfies the criterion"), where
  "representable" is `𝓡(L)`.
* Not formalized: the second sentence of Theorem 1.1 (i) (decidability of the criterion for
  each graph size), and Theorem 1.1 (ii) (undecidability of `𝓡(L)` from order tables),
  (iii) (minimum nonrepresentable lattice `L_0`, `|L_0| > 7`), (iv) (undecidability of full
  subgroup intervals). The brief says these need not be formalized.
-/

end ReaderA

-- ===== reader B: runs/2026-12-02T0428Z/O/congruence/B/reading.lean

/-! Reader B, target O86: finite congruence lattices, the graph criterion. -/

namespace ReaderB
namespace Congruence

/-- A finite algebra: a nonempty finite set with finitely many total operations of finite arity
(the list may be empty; arity zero gives constants). -/
structure FiniteAlgebra where
  carrier : Type
  [fintype : Fintype carrier]
  [nonempty : Nonempty carrier]
  numOps : ℕ
  arity : Fin numOps → ℕ
  op : (i : Fin numOps) → (Fin (arity i) → carrier) → carrier

attribute [instance] FiniteAlgebra.fintype FiniteAlgebra.nonempty

/-- An equivalence relation compatible with every operation. -/
def IsCongruence (B : FiniteAlgebra) (r : Setoid B.carrier) : Prop :=
  ∀ (i : Fin B.numOps) (x y : Fin (B.arity i) → B.carrier),
    (∀ j, r (x j) (y j)) → r (B.op i x) (B.op i y)

/-- The set of all congruences, ordered by inclusion of relations (this is the congruence lattice;
its meet is intersection and join is the least congruence above both, determined by the order). -/
def Con (B : FiniteAlgebra) : Type := {r : Setoid B.carrier // IsCongruence B r}

instance (B : FiniteAlgebra) : PartialOrder (Con B) :=
  inferInstanceAs (PartialOrder {r : Setoid B.carrier // IsCongruence B r})

/-- `R(L)`: `L` is isomorphic to the full congruence lattice of some finite algebra
(an order isomorphism onto all of `Con B`). -/
def Representable (L : Type) [PartialOrder L] : Prop :=
  ∃ B : FiniteAlgebra, Nonempty (L ≃o Con B)

/-- An `L`-colored complete graph: finite nonempty vertex set and symmetric `d` with `d p p = 0`. -/
structure ColoredGraph (L : Type) [Lattice L] [OrderBot L] where
  V : Type
  [fintype : Fintype V]
  [nonempty : Nonempty V]
  d : V → V → L
  symm : ∀ p q, d p q = d q p
  diag : ∀ p, d p p = ⊥

attribute [instance] ColoredGraph.fintype ColoredGraph.nonempty

namespace ColoredGraph

variable {L : Type} [Lattice L] [OrderBot L] (G : ColoredGraph L)

/-- A placement `f : A → A` is admissible if `d (f p) (f q) ≤ d p q` for all `p q`. -/
def Admissible (f : G.V → G.V) : Prop := ∀ p q, G.d (f p) (f q) ≤ G.d p q

/-- The color of an edge `{p,q}` (loops included). -/
def edgeColor : Sym2 G.V → L := Sym2.lift ⟨G.d, G.symm⟩

/-- `Γ_S`: adjacencies `{f p, f q}` for `{p,q} ∈ S` and `f` admissible; collapsed pairs
(`f p = f q`) are dropped, as they do not affect connectivity. -/
def Gamma (S : Finset (Sym2 G.V)) : SimpleGraph G.V :=
  SimpleGraph.fromRel fun x y =>
    ∃ p q, s(p, q) ∈ S ∧ ∃ f : G.V → G.V, G.Admissible f ∧ f p = x ∧ f q = y

/-- `a_S = ⋁_{{p,q} ∈ S} d(p,q)`. -/
def aS (S : Finset (Sym2 G.V)) : L := S.sup G.edgeColor

/-- The three conditions of the graph criterion. -/
structure Criterion : Prop where
  /-- (i) distinct vertices have nonzero color, and the triangle inequality holds. -/
  nonzero : ∀ p q, p ≠ q → G.d p q ≠ ⊥
  triangle : ∀ p q u, G.d p q ≤ G.d p u ⊔ G.d u q
  /-- (ii) reflection. -/
  reflection : ∀ a b : L, ¬ a ≤ b → ∃ p q, G.d p q ≤ a ∧ ¬ G.d p q ≤ b
  /-- (iii) connectivity. -/
  connectivity : ∀ S : Finset (Sym2 G.V), S.Nonempty → ∀ p q, G.d p q ≤ G.aS S →
    (G.Gamma S).Reachable p q

end ColoredGraph

/-- Theorem 1.1(i), first sentence, equivalently Theorem 2.2 (graph criterion): a finite nonempty
lattice is representable iff there is an `L`-colored complete graph satisfying (i)-(iii). -/
theorem readingGraphCriterion (L : Type) [Lattice L] [OrderBot L] [Finite L] [Nonempty L] :
    Representable L ↔ ∃ G : ColoredGraph L, G.Criterion := sorry

end Congruence
end ReaderB

/- AMBIGUITIES AND CHOICES. Parts (ii), (iii), (iv) of Theorem 1.1 (undecidability, minimal
nonrepresentable lattice, subgroup intervals) are NOT formalized.
1. Algebra: carrier is a `Type` with `Fintype` and `Nonempty`; `numOps` operations, the `i`th of
   arity `arity i : ℕ` and total on `Fin (arity i) → carrier`. Arity zero is a constant, and imposes
   no condition (the congruence condition is vacuous for the empty tuple: `r a a`).
2. Congruence lattice: congruences are `Setoid`s closed under the operations, ordered by inclusion
   (`Setoid` order: finer is smaller). I did not build a `Lattice` instance; since a lattice is
   determined by its order, `L ≃o Con B` is the same as lattice isomorphism. `Representable` needs
   only a `PartialOrder` on `L`. The representation is onto all of `Con B` (an order isomorphism),
   not an embedding into a sublattice.
3. `L` finite nonempty lattice with least element `0`: the text says `L` has least element `0`. Every
   finite nonempty lattice has one, so I take `[OrderBot L]` as a (consistent, since bot is unique)
   instance rather than proving it; `[Finite L] [Nonempty L]` are the hypotheses.
4. Colored graph: `d : V → V → L` with symmetry and `d p p = ⊥` as fields; vertex set a finite
   nonempty `Type`. Isomorphic copies are not identified (existence is all that matters).
5. Edges: "nonempty set `S` of edges" is a `Finset (Sym2 V)` (loops `s(p,p)` included; `V` finite, so
   every set of edges is a finset). `edgeColor` lifts `d` using symmetry. `S.Nonempty` hypothesis in (iii).
6. `Γ_S`: `SimpleGraph.fromRel` of "exists `p q` with `s(p,q) ∈ S`, admissible `f`, `f p = x`, `f q = y`";
   `fromRel` symmetrizes and removes loops (the collapsed pairs). Both orders of `p,q` are covered
   by `s(p,q) = s(q,p)`. Connectivity is `Reachable`, so `p = q` is trivially connected.
7. `a_S` is `Finset.sup` of colors over `S` (nonempty, so no junk from `⊥` for the empty join, and
   anyway the empty join would be `0`, matching the usual convention).
8. Conditions (i)-(iii) are bundled in `Criterion`. In (i), `d p q ≠ 0` is for `p ≠ q` as in the text;
   triangle inequality for all triples `p q u` (including repeated ones). In (ii), `a b` range over `L`.
9. The universe of `L`, carrier and vertex set is `Type` (no loss, finite sets).
-/

-- ===== reader C: runs/2026-12-02T0428Z/O/congruence/C/reading.lean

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
