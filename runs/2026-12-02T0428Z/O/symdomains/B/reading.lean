import Mathlib

namespace ReaderB

universe u

/-- Complex affine space `ℂ^N` (the fixed ambient space of the embedding). -/
abbrev CN (N : ℕ) := Fin N → ℂ

/-- An affine variety as a reduced complex algebraic set: the common zero set in `ℂ^N` of a set of
complex polynomials. -/
def IsAlgebraicSet {N : ℕ} (V : Set (CN N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin N) ℂ), V = {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}

/-- Semialgebraic subsets of `ℂ^N ≅ ℝ^(2N)`: the smallest class containing the sets `{P = 0}` and
`{P > 0}` for real polynomials `P` in the real and imaginary coordinates (`Sum.inl i` = real part of
`z i`, `Sum.inr i` = imaginary part), closed under finite union, intersection and complement. -/
inductive IsSemialgebraic {N : ℕ} : Set (CN N) → Prop
  | zero (P : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
      IsSemialgebraic {z | MvPolynomial.eval (Sum.elim (fun i => (z i).re) (fun i => (z i).im)) P = 0}
  | pos (P : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
      IsSemialgebraic {z | 0 < MvPolynomial.eval (Sum.elim (fun i => (z i).re) (fun i => (z i).im)) P}
  | union {A B : Set (CN N)} : IsSemialgebraic A → IsSemialgebraic B → IsSemialgebraic (A ∪ B)
  | inter {A B : Set (CN N)} : IsSemialgebraic A → IsSemialgebraic B → IsSemialgebraic (A ∩ B)
  | compl {A : Set (CN N)} : IsSemialgebraic A → IsSemialgebraic Aᶜ

/-- `f : A → F` is holomorphic on the (possibly singular) set `A ⊆ E`: near each point of `A`, `f` is
the restriction of a complex differentiable map defined on an open neighbourhood in `E`. -/
def IsHol {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (A : Set E) (f : A → F) : Prop :=
  ∀ p : A, ∃ W : Set E, IsOpen W ∧ (p : E) ∈ W ∧ ∃ h : E → F, DifferentiableOn ℂ h W ∧
    ∀ x : A, (x : E) ∈ W → h x = f x

/-- `A` and `B` are biholomorphic: mutually inverse holomorphic maps `A → B`, `B → A`. -/
def IsBiholomorphic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (A : Set E) (B : Set F) : Prop :=
  ∃ (f : A → B) (g : B → A), IsHol A (fun x => (f x : F)) ∧ IsHol B (fun y => (g y : E)) ∧
    Function.LeftInverse g f ∧ Function.RightInverse g f

/-- `U ⊆ ℂ^N` is smooth (a complex submanifold): every point has an open neighbourhood `W` and a
biholomorphic chart `Φ : W → Φ(W)` (open, with holomorphic inverse `Ψ`) straightening `U` to a
coordinate plane: `Φ(W ∩ U) = Φ(W) ∩ {w | w i = 0 for i ≥ k}`. -/
def IsSmoothSet {N : ℕ} (U : Set (CN N)) : Prop :=
  ∀ p ∈ U, ∃ (k : ℕ) (W : Set (CN N)) (Φ Ψ : CN N → CN N),
    IsOpen W ∧ p ∈ W ∧ DifferentiableOn ℂ Φ W ∧ IsOpen (Φ '' W) ∧
    DifferentiableOn ℂ Ψ (Φ '' W) ∧ (∀ z ∈ W, Ψ (Φ z) = z) ∧
    Φ '' (W ∩ U) = Φ '' W ∩ {w | ∀ i : Fin N, k ≤ i.val → w i = 0}

/-- A bounded symmetric domain in `ℂ^m`: nonempty connected bounded open set such that every point
`p` has a holomorphic involution `s` of the domain with `p` as an isolated fixed point. -/
def IsBoundedSymmetricDomain {m : ℕ} (D : Set (CN m)) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
  ∀ p ∈ D, ∃ s : CN m → CN m,
    Set.MapsTo s D D ∧ DifferentiableOn ℂ s D ∧ (∀ z ∈ D, s (s z) = z) ∧ s p = p ∧
    ∃ W : Set (CN m), IsOpen W ∧ p ∈ W ∧ ∀ z ∈ D ∩ W, s z = z → z = p

/-- Theorem 1.1. `V` is an affine variety in `ℂ^N`; `U` is a nonempty connected semialgebraic bounded
subset, open in `V`; `Γ` (discrete) acts faithfully on `U` by biholomorphisms, properly, with compact
quotient. Conclusion: `U` is smooth and biholomorphic to a bounded symmetric domain in some `ℂ^m`. -/
theorem readingMain {N : ℕ} {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (V U : Set (CN N)) (hV : IsAlgebraicSet V) (hUV : U ⊆ V)
    (hUopen : ∃ O : Set (CN N), IsOpen O ∧ U = V ∩ O)
    (hUconn : IsConnected U) (hUbdd : Bornology.IsBounded U) (hUsa : IsSemialgebraic U)
    [MulAction Γ U] [FaithfulSMul Γ U]
    (hhol : ∀ γ : Γ, IsHol U (fun x : U => ((γ • x : U) : CN N)))
    (hproper : IsProperMap (fun q : Γ × U => (q.1 • q.2, q.2)))
    (hcompact : CompactSpace (Quotient (MulAction.orbitRel Γ U))) :
    IsSmoothSet U ∧ ∃ (m : ℕ) (D : Set (CN m)), IsBoundedSymmetricDomain D ∧ IsBiholomorphic U D :=
  sorry

/-!
Ambiguities and choices.

* Affine variety: a reduced algebraic set, i.e. the zero set of an arbitrary set of polynomials in the
  fixed coordinates of `ℂ^N`. Irreducibility is not assumed (the text says only "reduced complex algebraic
  set"). Boundedness is boundedness in `ℂ^N` (sup metric on `Fin N → ℂ`), "in this embedding".
* Semialgebraic: Mathlib has no semialgebraic sets, so `IsSemialgebraic` is the inductive class of finite
  Boolean combinations of `{P = 0}` and `{P > 0}` with `P` a real polynomial in the `2N` real and
  imaginary coordinates. Non-strict inequalities are obtained from complement/union.
* "Open subset of a variety": open in the subspace topology of `V`, i.e. `U = V ∩ O` with `O` open in `ℂ^N`.
  "Nonempty connected": `IsConnected U` (includes nonempty) in the subspace topology (same as in `ℂ^N`).
* Holomorphic maps on a possibly singular set: defined locally as restrictions of holomorphic maps on
  open subsets of the ambient space (`IsHol`); this is the standard notion for reduced analytic sets in
  an affine embedding. A biholomorphism is a holomorphic bijection with holomorphic inverse. `γ` acting by
  biholomorphism is `IsHol` for each `γ`; the inverse is the action of `γ⁻¹`, so it is automatic.
* Group of biholomorphisms: an action of `Γ` on `U` that is faithful (`FaithfulSMul`), with each element
  holomorphic. `Γ` carries the discrete topology (`DiscreteTopology`), so proper discontinuity is
  `IsProperMap (γ, x) ↦ (γ x, x)` on `Γ × U`, as in the text. Finite stabilizers are allowed. `Γ` lives in
  `Type u` (any universe).
* Compact quotient: `CompactSpace` of the orbit-relation quotient with the quotient topology
  from the subspace topology of `U`.
* Smooth: `IsSmoothSet` says `U` is a complex submanifold of `ℂ^N` (of possibly varying dimension
  `k`; locally flattened by a holomorphic chart with holomorphic inverse). The text does not define
  smoothness; this is the reading for an analytic subset. Chart index `k ≤ i.val` is a comparison of
  naturals, no subtraction.
* Bounded symmetric domain: a domain (nonempty, open, connected) bounded in some `ℂ^m` with, at every `p`,
  a holomorphic involution of the domain fixing `p` as an isolated fixed point (isolated within the domain).
  `m = 0` is allowed (a point), matching the zero-dimensional remark. Holomorphic on an open set is
  `DifferentiableOn ℂ`. The "complex vector space" is taken as `ℂ^m`.
* "Biholomorphic to a bounded symmetric domain": `IsBiholomorphic U D` for some such `D ⊆ ℂ^m`, `m` free.
* The biholomorphism maps are subtype maps, so there are no junk values off `U`, `D`.
-/

end ReaderB
