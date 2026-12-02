import Mathlib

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
