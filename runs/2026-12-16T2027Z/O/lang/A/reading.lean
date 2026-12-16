import Mathlib

/-!
Blind reading A of the claim (abstract, second paragraph, first two sentences):

  "On a projective variety of general type over an algebraically closed field of characteristic
   zero, the union of positive-dimensional subvarieties that fail to be of general type is a
   proper closed subset."

Case D = ∅ only. `IsProj` and `GenType` are parameters fixed by the program.
-/

namespace ReaderLA

open AlgebraicGeometry CategoryTheory

/-- `X` (with structure morphism `π : X ⟶ Spec k`) is a *variety over `k`*: an integral scheme,
separated and of finite type over `k` (finite type = locally of finite type + quasi-compact).
Integrality includes nonemptiness (`IsIntegral.nonempty`), so the empty scheme is not a
variety. -/
class IsVariety {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of k)) : Prop
    where
  integral : IsIntegral X
  separated : IsSeparated π
  locallyOfFiniteType : LocallyOfFiniteType π
  quasiCompact : QuasiCompact π

/-- A *subvariety* of `X`: a closed immersion `i : Y ⟶ X` from an integral scheme `Y`.
Its structure morphism over `k` is `i ≫ π`. `X` itself (via `𝟙 X`) is a subvariety;
closed points (Spec k) are subvarieties of dimension 0. -/
structure IsSubvariety {X Y : Scheme.{0}} (i : Y ⟶ X) : Prop where
  closedImmersion : IsClosedImmersion i
  integral : IsIntegral Y

/-- The exceptional locus `E(X, ∅)`: the union, inside the underlying space of `X`, of the
images of all subvarieties `i : Y ⟶ X` with `Y` of positive (topological Krull) dimension such
that `Y`, over `k` via `i ≫ π`, is not of general type.
If there is no such `Y`, this is `∅`. -/
def exceptionalLocus
    (GenType : ∀ {k : Type} [Field k] {Y : Scheme.{0}},
      (Y ⟶ Spec (CommRingCat.of k)) → Prop)
    {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of k)) : Set X :=
  ⋃ (Y : Scheme.{0}) (i : Y ⟶ X) (_ : IsSubvariety i)
    (_ : 0 < topologicalKrullDim Y) (_ : ¬ GenType (i ≫ π)), Set.range i

/-- **Lang's geometric conjecture** (as claimed proved in the source): for a projective variety
`X` of general type over an algebraically closed field `k` of characteristic zero, the union of
positive-dimensional subvarieties not of general type is a closed, proper subset of `X`. -/
theorem reading_lang
    (IsProj : ∀ {k : Type} [Field k] {X : AlgebraicGeometry.Scheme.{0}},
      (X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)
    (GenType : ∀ {k : Type} [Field k] {Y : AlgebraicGeometry.Scheme.{0}},
      (Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) → Prop)
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of k))
    (hvar : IsVariety π) (hproj : IsProj π) (hgen : GenType π) :
    IsClosed (exceptionalLocus GenType π) ∧ exceptionalLocus GenType π ≠ Set.univ := by
  sorry

end ReaderLA

/-!
## Ambiguities and choices

1. *Variety.* Read as: integral scheme, separated and of finite type over `k`
   (`IsIntegral X`, `IsSeparated π`, `LocallyOfFiniteType π`, `QuasiCompact π`). The source's
   theorem says "Let X be integral and projective over k". Projectivity is the opaque `IsProj π`;
   I add separated/finite type explicitly because `IsProj` is opaque (they are implied by any
   reasonable reading of "projective"). Integrality excludes the empty scheme. Geometric
   integrality = integrality here since `k` is algebraically closed.

2. *Algebraically closed, characteristic zero:* `[IsAlgClosed k] [CharZero k]`.

3. *Subvariety.* Read as an integral closed subscheme, encoded as a closed immersion
   `i : Y ⟶ X` with `Y` integral (source: "integral closed subvariety Y ⊂ X"). Alternative: a
   closed irreducible subset `Z ⊆ X` with its reduced induced structure. The two agree: every
   closed irreducible `Z` carries exactly one integral closed subscheme structure (the reduced
   one), and every integral closed subscheme has closed irreducible image. The only difference
   is that quantifying over all closed immersions also ranges over all schemes isomorphic over
   `X` to the reduced one; this is harmless if `GenType` is invariant under isomorphism over
   `k` (as general type is). If `GenType` is not isomorphism-invariant, my union can only be
   larger (a `Z` counts as soon as one of its presentations fails `GenType`).
   `X` itself (via `𝟙 X`) is a subvariety; since `GenType π` is assumed, it does not contribute
   (again modulo isomorphism invariance of `GenType`). Subvarieties of `X` are automatically
   varieties over `k` via `i ≫ π` (closed immersions are separated and of finite type).

4. *Structure morphism of a subvariety:* `i ≫ π : Y ⟶ Spec k`; `GenType` is applied to it.

5. *Positive-dimensional:* `0 < topologicalKrullDim Y` (Krull dimension of the underlying space
   of `Y`, valued in `WithBot ℕ∞`). Since `i` is a homeomorphism onto the closed set
   `range i`, this equals the dimension of the closed subset `range i ⊆ X`. Points
   (dimension 0) are excluded, as in the source ("of positive dimension"); the empty scheme is
   not integral, so it never appears (its dimension would be `⊥`, also excluded).

6. *Union:* a `Set X` (subset of the underlying topological space of `X`), the union of the
   images `Set.range i`. Empty union = `∅` (then the claim is trivially true).

7. *Closed:* `IsClosed` in the Zariski topology of `X` (the scheme's underlying space).
   *Proper:* `≠ Set.univ`, i.e. a proper subset of (the underlying space of) `X`. The source
   speaks of `E(X,D)` with reduced structure; only the underlying set matters for "proper closed
   subset".

8. *Base field and universe:* `k : Type`, schemes in `Scheme.{0}` as the brief requires. Since
   `X` is a `k`-variety the field is not quantified over extensions; the base-change statement of
   the source's theorem is not part of the claim read here.

9. *No boundary:* `D = ∅`, no ample `H`, no constant `b`, per the brief. With `D = ∅`,
   "of log general type relative to D" is "of general type" (source), i.e. `GenType`.
-/
