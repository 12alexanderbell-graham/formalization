import Mathlib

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
