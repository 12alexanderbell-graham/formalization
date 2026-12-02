import Mathlib

/-!
# Reading C of O84: symmetry of semialgebraic bounded domains with compact quotient

Source: symdomains/sources/excerpts.tex (abstract, the introduction's conventions, and the
main theorem of the introduction).
-/

open Set

noncomputable section

namespace ReaderC

/-- A complex affine variety, realised as a closed algebraic subset of ℂ^N: the common zero
set of some family of complex polynomials. The fixed embedding is the inclusion of this
subset in `Fin N → ℂ`. -/
def IsComplexAlgSet {N : ℕ} (V : Set (Fin N → ℂ)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin N) ℂ), V = {z | ∀ p ∈ I, MvPolynomial.eval z p = 0}

/-- Real and imaginary coordinates of z ∈ ℂ^N, indexed by Fin N ⊕ Fin N:
`inl k` is Re z_k and `inr k` is Im z_k. -/
def realCoords {N : ℕ} (z : Fin N → ℂ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (fun k => (z k).re) (fun k => (z k).im)

/-- Finite Boolean combinations of polynomial equalities and strict polynomial
inequalities in the real and imaginary coordinates (the text's semialgebraic sets).
Non-strict inequalities and ≠ are obtained by Boolean combinations. -/
inductive IsSemialgebraicSet (N : ℕ) : Set (Fin N → ℂ) → Prop
  | atomEq (p : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
      IsSemialgebraicSet N {z | MvPolynomial.eval (realCoords z) p = 0}
  | atomPos (p : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
      IsSemialgebraicSet N {z | 0 < MvPolynomial.eval (realCoords z) p}
  | compl (S : Set (Fin N → ℂ)) : IsSemialgebraicSet N S → IsSemialgebraicSet N Sᶜ
  | union (S T : Set (Fin N → ℂ)) :
      IsSemialgebraicSet N S → IsSemialgebraicSet N T → IsSemialgebraicSet N (S ∪ T)
  | inter (S T : Set (Fin N → ℂ)) :
      IsSemialgebraicSet N S → IsSemialgebraicSet N T → IsSemialgebraicSet N (S ∩ T)

/-- Holomorphic on a subset S of a complex normed space, in the sense of a submanifold:
at each point p ∈ S there is an open neighbourhood W and a holomorphic (differentiable on W)
function g on W that agrees with f on S ∩ W. For an open S this is ordinary holomorphy. -/
def HolomorphicOn' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (S : Set E) (f : E → F) : Prop :=
  ∀ p ∈ S, ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ ∃ g : E → F,
    DifferentiableOn ℂ g W ∧ ∀ z ∈ S ∩ W, g z = f z

/-- A subset U of ℂ^N is smooth: it is a complex submanifold of ℂ^N. Near each point p of U
it is the zero set, inside an open neighbourhood W of p, of finitely many holomorphic
functions f_j whose differentials at p are ℂ-linearly independent. -/
def IsSmoothComplexSubset {N : ℕ} (U : Set (Fin N → ℂ)) : Prop :=
  ∀ p ∈ U, ∃ W : Set (Fin N → ℂ), IsOpen W ∧ p ∈ W ∧ ∃ (m : ℕ) (f : Fin m → (Fin N → ℂ) → ℂ),
    (∀ j, DifferentiableOn ℂ (f j) W) ∧
    U ∩ W = {z | z ∈ W ∧ ∀ j, f j z = 0} ∧
    LinearIndependent ℂ (fun j => fderiv ℂ (f j) p)

/-- U ⊆ ℂ^N and D ⊆ ℂ^m are biholomorphic: holomorphic maps Φ : U → D and Ψ : D → U,
mutually inverse on U and D. -/
def IsBiholomorphicTo {N m : ℕ} (U : Set (Fin N → ℂ)) (D : Set (Fin m → ℂ)) : Prop :=
  ∃ Φ : (Fin N → ℂ) → (Fin m → ℂ), ∃ Ψ : (Fin m → ℂ) → (Fin N → ℂ),
    HolomorphicOn' U Φ ∧ HolomorphicOn' D Ψ ∧
    MapsTo Φ U D ∧ MapsTo Ψ D U ∧
    (∀ z ∈ U, Ψ (Φ z) = z) ∧ (∀ w ∈ D, Φ (Ψ w) = w)

/-- A bounded symmetric domain: a bounded connected open subset D of ℂ^m such that at each
point a of D there is a holomorphic involution σ of D with σ a = a, and a is an isolated
fixed point of σ in D. -/
def IsBoundedSymmetricDomain {m : ℕ} (D : Set (Fin m → ℂ)) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
  ∀ a ∈ D, ∃ σ : (Fin m → ℂ) → (Fin m → ℂ),
    HolomorphicOn' D σ ∧ MapsTo σ D D ∧ (∀ z ∈ D, σ (σ z) = z) ∧ σ a = a ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ D, dist z a < r → σ z = z → z = a

/-- Theorem (main theorem of the introduction). Let V ⊆ ℂ^N be a complex affine variety
(closed algebraic subset with the fixed embedding), and let U ⊆ V be a nonempty connected
bounded semialgebraic set that is open in V. Let Γ be a group acting on U by biholomorphisms
φ γ : U → U, properly discontinuously, with U/Γ compact. Then U is smooth and biholomorphic
to a bounded symmetric domain. -/
theorem reading_theorem_1_1 :
    ∀ (N : ℕ) (V : Set (Fin N → ℂ)), IsComplexAlgSet V →
    ∀ (U : Set (Fin N → ℂ)), U ⊆ V → (∃ O : Set (Fin N → ℂ), IsOpen O ∧ U = V ∩ O) →
      IsConnected U → Bornology.IsBounded U → IsSemialgebraicSet N U →
      ∀ (Γ : Type) [Group Γ] (φ : Γ → (Fin N → ℂ) → (Fin N → ℂ)),
        (∀ γ : Γ, MapsTo (φ γ) U U ∧ HolomorphicOn' U (φ γ)) →
        (∀ x ∈ U, φ 1 x = x) →
        (∀ g h : Γ, ∀ x ∈ U, φ (g * h) x = φ g (φ h x)) →
        (∀ K : Set (Fin N → ℂ), K ⊆ U → IsCompact K → {γ : Γ | ∃ x ∈ K, φ γ x ∈ K}.Finite) →
        (∃ K : Set (Fin N → ℂ), K ⊆ U ∧ IsCompact K ∧ ∀ x ∈ U, ∃ γ : Γ, φ γ x ∈ K) →
        IsSmoothComplexSubset U ∧
          ∃ (m : ℕ) (D : Set (Fin m → ℂ)), IsBoundedSymmetricDomain D ∧ IsBiholomorphicTo U D := by
  sorry

end ReaderC

end

/-
## Comment block: ambiguities and choices

1. Affine variety: a complex affine variety is taken as a closed algebraic subset V of
   ℂ^N, the image of the fixed closed embedding, i.e. the common zero set of complex
   polynomials (`IsComplexAlgSet`). A reduced algebraic set is determined by its
   zero set, so the reduced structure is automatic. The subspace topology from ℂ^N is
   the complex-space topology used by the text.
2. Open in V: "U is open in V" is encoded as U = V ∩ O for some open O ⊆ ℂ^N.
   Connectedness and boundedness are taken in ℂ^N (boundedness "in this embedding").
   Nonemptiness is part of `IsConnected` (the text's convention is "nonempty
   connected", and the zero-dimensional case is a point).
3. Semialgebraic: Mathlib has no usable notion, so it is defined from the text. Real
   and imaginary coordinates are `realCoords`, indexed by Fin N ⊕ Fin N. Atoms are the
   sets {z | p(coords z) = 0} and {z | 0 < p(coords z)} for real polynomials p in 2N
   variables; the family is closed under complement, finite union and finite intersection
   (inductive `IsSemialgebraicSet`). Non-strict inequalities and ≠ arise from these
   Boolean combinations, so this is the text's "finite Boolean combination".
4. Holomorphy on a non-open set: U and D are not open in the ambient space (U is open in
   V, which may be singular). `HolomorphicOn'` is the local-extension notion: f is
   holomorphic on S if near each point it agrees on S with a function holomorphic on an
   open ambient neighbourhood. For open D it agrees with ordinary holomorphy.
5. Smoothness: "U is smooth" is read as "U is a complex submanifold of ℂ^N", given by
   local defining holomorphic functions with ℂ-linearly independent differentials
   (`IsSmoothComplexSubset`). The text does not spell this out; this is the standard
   meaning, and the number m of defining functions is free (dimension N - m locally).
6. Biholomorphic: `IsBiholomorphicTo` asks for holomorphic maps (in the local-extension
   sense) both ways, mutually inverse on U and D.
7. Bounded symmetric domain: the text's definition is encoded literally: bounded domain
   (open, connected, bounded, nonempty via IsConnected), and at each a there is a
   holomorphic involution σ of D (σ ∘ σ = id on D, σ maps D to D, holomorphic on D)
   with σ a = a and a isolated fixed point in D (∃ r > 0 with no other fixed point of σ
   in the ball of radius r about a within D).
8. Group action: the group Γ acts on U through φ : Γ → maps of ambient ℂ^N. We require
   φ γ to map U to U and be holomorphic on U, and the identity and composition laws on U.
   Each φ γ is then biholomorphic on U, since φ γ⁻¹ is its inverse and is also holomorphic
   on U by hypothesis. Using the ambient φ avoids dependent types in the subtype U.
9. Proper discontinuity: the text's properness with Γ discrete is encoded as: for each
   compact K ⊆ U, the set {γ | some x ∈ K has φ γ x ∈ K} is finite. Finite stabilizers
   are allowed, as the text says.
10. Compact quotient: the text's U/Γ compact is encoded as the existence of a compact
    K ⊆ U meeting every orbit. This is equivalent to compactness of the quotient
    topology on U/Γ, because the quotient map is open and U is locally compact. We did
    not build the quotient space in Lean.
11. Quantifiers: the theorem is ∀ N, V, U, Γ, φ, under the stated hypotheses, the
    conclusion. Γ is a Type with a Group instance, which covers arbitrary (possibly
    countable or uncountable discrete) groups.
12. No decimals in the module doc; the decimal-numbered theorem label appears only in the
    comment blocks.
-/
