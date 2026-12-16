import Mathlib

open AlgebraicGeometry CategoryTheory

namespace ReaderLB

/-- `f : X ⟶ Spec k` makes `X` a variety over `k`: `X` integral (nonempty, reduced, irreducible),
and `f` separated, quasi-compact and locally of finite type (so of finite type). -/
def IsVariety {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsIntegral X ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f

/-- A subvariety of `X` (over `k` via `f`) is a closed immersion `i : Y ⟶ X` with `Y` integral.
Its structure morphism to `Spec k` is `i ≫ f`. -/
def IsSubvariety {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    {Y : Scheme.{0}} (i : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ IsClosedImmersion i

/-- Positive-dimensional: the Krull dimension of the underlying topological space of `Y` is `> 0`
(so a closed point, of dimension 0, is excluded; the empty scheme has dimension `⊥` and is
excluded anyway by integrality). -/
def PosDim (Y : Scheme.{0}) : Prop := 0 < topologicalKrullDim Y

/-- The exceptional set: union of the images of all positive-dimensional subvarieties
that are not of general type. -/
def exceptionalSet (GenType : ∀ {k : Type} [Field k] {Y : Scheme.{0}},
      (Y ⟶ Spec (CommRingCat.of k)) → Prop)
    {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Set X :=
  {x | ∃ (Y : Scheme.{0}) (i : Y ⟶ X), IsSubvariety f i ∧ PosDim Y ∧
        ¬ GenType (i ≫ f) ∧ x ∈ Set.range i}

theorem reading_lang
    (IsProj : ∀ {k : Type} [Field k] {X : AlgebraicGeometry.Scheme.{0}},
      (X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)
    (GenType : ∀ {k : Type} [Field k] {Y : AlgebraicGeometry.Scheme.{0}},
      (Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
    (hvar : IsVariety f) (hproj : IsProj f) (hgen : GenType f) :
    IsClosed (exceptionalSet GenType f) ∧ exceptionalSet GenType f ≠ Set.univ := sorry

/-
Ambiguities and choices.

* Variety over k: X integral, f separated, quasi-compact, locally of finite type. The source
  works with "integral and projective over k"; IsProj is a parameter, and projective implies all
  of these, so hvar is redundant-but-harmless (it also supplies integrality, which projectivity
  alone does not). Integral includes nonempty.
* Algebraically closed / char 0: IsAlgClosed k, CharZero k as instance arguments on the field k.
* Subvariety: closed immersion i : Y -> X with Y integral (so closed integral subscheme, possibly
  with different representatives of the same closed subset). Since X is reduced, integral closed
  subschemes correspond bijectively to irreducible closed subsets (reduced induced structure), and
  two closed immersions with the same image are isomorphic over X, so GenType (assumed
  isomorphism-invariant, not enforced) gives the same answer: the choice does not change the
  claim. The structure morphism is i ≫ f. Y is not required to be a variety separately (it
  is one automatically: closed immersion into a finite type separated k-scheme).
* Positive-dimensional: topological Krull dimension of Y > 0. For integral varieties over k this
  equals dimension > 0. Points (dim 0) are excluded, as in the source ("of positive dimension").
* X itself is a subvariety (i = id), of general type by hgen, so it never enters the union
  (also it is excluded as the union is meant of proper ones). No junk: dimension-0 X would make
  hgen unusual but nothing breaks; the set would then be empty.
* Union: set of points of X lying in the image of such an i. Closed: IsClosed in Zariski topology
  of the underlying space of X. Proper: not equal to Set.univ (the whole underlying space of X);
  as X is irreducible this equals its being a proper closed subset in the sense of containing
  no dense open. Note: empty set is allowed (it is proper and closed).
* The Lean statement holds for arbitrary families IsProj, GenType (parameters); GenType is
  applied to subvarieties via i ≫ f, even if not smooth (the source defines it via resolution).
* Quantification over Y in universe 0 only; subvarieties of finite type over k live in Type 0
  up to iso, so no loss.
-/

end ReaderLB
