import Mathlib

open CategoryTheory

namespace ReaderLC

/-!
Reading of: "On a projective variety of general type over an algebraically closed field of
characteristic zero, the union of positive-dimensional subvarieties that fail to be of general
type is a proper closed subset." (D = empty; no boundary, no ample class, no constant b.)

`IsProj` and `GenType` are the two parameters fixed by the brief; Mathlib has no definitions
for them. Everything else is defined below.
-/

/-- A variety over `k`, the structure morphism being `f : X ⟶ Spec k`: an integral scheme of
finite type over `k` which is separated over `k`. Degenerate cases: the empty scheme is excluded
because integrality includes nonemptiness; a one-point scheme (a point) is allowed. -/
def IsVarietyOver {k : Type} [Field k] {X : AlgebraicGeometry.Scheme.{0}}
    (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ AlgebraicGeometry.IsSeparated f ∧
    AlgebraicGeometry.LocallyOfFiniteType f

/-- A subvariety of `X` is given as a closed immersion `i : Z ⟶ X` from an integral scheme `Z`.
Its image is a closed irreducible subset of `X`, and `i` is a closed immersion, so `Z` is the
reduced induced closed subscheme on that image (unique up to isomorphism). Using closed
immersions (rather than arbitrary closed subsets) fixes the structure morphism `i ≫ f` to `Spec k`
that `GenType` is applied to. The whole space `X` (with `i = 𝟙 X`) counts as a subvariety. -/
def IsSubvariety {X : AlgebraicGeometry.Scheme.{0}} (Z : AlgebraicGeometry.Scheme.{0})
    (i : Z ⟶ X) : Prop :=
  AlgebraicGeometry.IsClosedImmersion i ∧ AlgebraicGeometry.IsIntegral Z

/-- The union of all positive-dimensional subvarieties of `X` over `k` that fail to be of
general type (`¬ GenType (i ≫ f)`), as a subset of the underlying space of `X`. Positive
dimension means `1 ≤ topologicalKrullDim Z`, the Krull dimension of the underlying topological
space of `Z` (points have dimension 0, so they are excluded). If no such subvariety exists the
union is the empty set. -/
def NonGenTypeLocus {k : Type} [Field k]
    (GenType : ∀ {k : Type} [Field k] {Y : AlgebraicGeometry.Scheme.{0}},
      (Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)
    {X : AlgebraicGeometry.Scheme.{0}} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) :
    Set X :=
  {x | ∃ (Z : AlgebraicGeometry.Scheme.{0}) (i : Z ⟶ X),
    IsSubvariety Z i ∧ 1 ≤ topologicalKrullDim Z ∧ ¬ GenType (i ≫ f) ∧ x ∈ Set.range i}

/-- Lang's geometric conjecture, D = empty case, as stated in the abstract. Hypotheses: `X` is a
variety over an algebraically closed field `k` of characteristic zero, `X` is projective
(`IsProj f`), and `X` is of general type (`GenType f`). Conclusion: the non-general-type locus
is closed in the Zariski topology of `X` and is a proper subset of `X` (not all of `X`). -/
theorem reading_lang
    (IsProj : ∀ {k : Type} [Field k] {X : AlgebraicGeometry.Scheme.{0}},
      (X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)
    (GenType : ∀ {k : Type} [Field k] {Y : AlgebraicGeometry.Scheme.{0}},
      (Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (X : AlgebraicGeometry.Scheme.{0}) (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k))
    (hvar : IsVarietyOver f) (hproj : IsProj f) (hgen : GenType f) :
    IsClosed (NonGenTypeLocus GenType f) ∧ NonGenTypeLocus GenType f ≠ Set.univ := sorry

end ReaderLC

/-!
## Choices and ambiguities (comment block)

1. `IsProj` and `GenType` are parameters with the exact types from the brief; `IsProj` is applied
   only to `f`, `GenType` is applied to `f` (the variety itself) and to `i ≫ f` (each subvariety).
   The claim is only as strong as these predicates. In particular the proof of the source needs
   `GenType` to be invariant under isomorphism of `Z` over `k` and to match the source's
   "log general type with D = empty" (big canonical class on a resolution); neither is enforced here.
   If `GenType` is not isomorphism-invariant, the statement can be false, or vacuous, with respect to
   the intended meaning.

2. Variety over `k`: integral, separated, locally of finite type over `k` (the structure morphism
   `f`). The source says "projective variety", so `IsProj` supplies the rest; the extra hypotheses
   only make the variety notion standard. Because `IsProj` is a free parameter, `hvar` is an extra
   hypothesis. Dropping it or strengthening it to finite type (so the morphism is of finite type,
   not just locally) would not change the claim for projective `X` in practice, but this was not
   checked.

3. Field: `k : Type` with `[IsAlgClosed k] [CharZero k]`. Characteristic zero is `CharZero k`.

4. Subvariety: a pair `(Z, i)` with `i` a closed immersion and `Z` integral. The brief allowed either a
   closed subscheme or a closed irreducible subset. Choice made: a closed immersion from an
   integral `Z`. For a closed irreducible subset `W` with the reduced structure, there is exactly
   one such `Z` (up to isomorphism over `X`), so the set-theoretic union of images is the same. The
   only difference would arise for non-reduced closed subschemes, which are excluded by
   `IsIntegral Z`. So the choice does not change the claim, provided `GenType` is
   isomorphism-invariant (see 1).

5. Positive-dimensional: `1 ≤ topologicalKrullDim Z`, the Krull dimension of the topological space
   of `Z`. For integral finite-type `Z` over a field this equals the algebraic dimension
   (transcendence degree). Dimension 0 means `Z` is a point and is excluded. The empty scheme is
   never a subvariety, since `IsIntegral` requires nonemptiness. The `WithBot ℕ∞` values are
   handled by the `1 ≤` comparison.

6. Union: a set of points of `X`, taken as the union of the images `Set.range i` over all
   admissible `(Z, i)` with `¬ GenType (i ≫ f)`. Taking the images of all admissible `i` gives the
   union of the subvarieties as sets, independent of the choice of closed immersion (see 4).

7. Closed: `IsClosed` in the topology of the underlying space of `X` (Zariski topology of a scheme).
   Proper: `≠ Set.univ`, i.e. not all of `X`. Degenerate cases: if there are no bad subvarieties the
   locus is `∅`, which is closed and proper for nonempty `X`. Including `X` itself as a
   subvariety is harmless because `GenType f` holds by hypothesis.

8. Whether the source's claim includes the case where the union is empty or all of `X`: the source
   says "proper closed subset", so emptiness is allowed and `X` itself is excluded. The definition
   matches this.

9. Not checked: whether `Set.range i` for `i : Z ⟶ X` uses the intended coercion of a scheme
   morphism to a function (Mathlib uses the same `Set.range f` for scheme morphisms in
   `Morphisms/ClosedImmersion.lean`).
-/
