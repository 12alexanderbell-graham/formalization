import Mathlib

/-! Target O, run 2026-12-02T0428Z: readers A, B, C of symdomains, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0428Z/O/symdomains/A/reading.lean

/-!
# Blind reading A of O84: symmetry of semialgebraic bounded domains with compact quotient

Complex affine varieties with a fixed embedding in `ℂ^N`, semialgebraic sets (in real and
imaginary coordinates), holomorphic maps and biholomorphisms of possibly singular subsets,
properly discontinuous actions with compact quotient, smoothness, bounded symmetric domains,
and Theorem 1.1.
-/

open Topology

namespace ReaderA

/-- `ℂ^N`. -/
abbrev CN (N : ℕ) := Fin N → ℂ

/-- A complex affine variety with its fixed closed algebraic embedding in `ℂ^N`: a reduced
complex algebraic set, i.e. the common zero set in `ℂ^N` of a set of polynomials. -/
def IsAffineVariety {N : ℕ} (V : Set (CN N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin N) ℂ), V = {z | ∀ P ∈ S, MvPolynomial.eval z P = 0}

/-- Real and imaginary coordinates of `z ∈ ℂ^N`, as a point of `ℝ^(N ⊕ N)`. -/
def reIm {N : ℕ} (z : CN N) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

/-- Semialgebraic subsets of `ℂ^N`: finite Boolean combinations of sets `{P = 0}` and `{P > 0}`
for real polynomials `P` in the real and imaginary coordinates. -/
inductive IsSemialgebraic {N : ℕ} : Set (CN N) → Prop
  | eq (P : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
      IsSemialgebraic {z | MvPolynomial.eval (reIm z) P = 0}
  | pos (P : MvPolynomial (Fin N ⊕ Fin N) ℝ) :
      IsSemialgebraic {z | 0 < MvPolynomial.eval (reIm z) P}
  | compl {S : Set (CN N)} : IsSemialgebraic S → IsSemialgebraic Sᶜ
  | union {S T : Set (CN N)} : IsSemialgebraic S → IsSemialgebraic T → IsSemialgebraic (S ∪ T)
  | inter {S T : Set (CN N)} : IsSemialgebraic S → IsSemialgebraic T → IsSemialgebraic (S ∩ T)

/-- A map `f : A → ℂ^M` on an arbitrary subset `A ⊆ ℂ^N` is holomorphic if near each point of
`A` it is the restriction of a holomorphic map defined on an open subset of `ℂ^N`
(the standard notion of holomorphic function on a reduced complex space embedded in `ℂ^N`). -/
def IsHolomorphicOn {N M : ℕ} (A : Set (CN N)) (f : A → CN M) : Prop :=
  ∀ p : A, ∃ W : Set (CN N), IsOpen W ∧ (p : CN N) ∈ W ∧
    ∃ G : CN N → CN M, DifferentiableOn ℂ G W ∧ ∀ q : A, (q : CN N) ∈ W → f q = G q

/-- `A ⊆ ℂ^N` and `B ⊆ ℂ^M` are biholomorphic: there is a bijection `A ≃ B` holomorphic in both
directions. -/
def Biholomorphic {N M : ℕ} (A : Set (CN N)) (B : Set (CN M)) : Prop :=
  ∃ e : A ≃ B, IsHolomorphicOn A (fun a => (e a : CN M)) ∧
    IsHolomorphicOn B (fun b => (e.symm b : CN N))

/-- `Γ` acts on `U` by biholomorphisms: each `γ` acts by a holomorphic map `U → U` (its inverse
is the action of `γ⁻¹`, hence also holomorphic). -/
def ActsByBiholomorphisms {N : ℕ} (U : Set (CN N)) (Γ : Type*) [Group Γ] [MulAction Γ U] :
    Prop :=
  ∀ γ : Γ, IsHolomorphicOn U (fun x => ((γ • x : U) : CN N))

/-- `U ⊆ ℂ^N` is smooth, i.e. a complex submanifold of `ℂ^N`: each point `p ∈ U` has an open
neighbourhood `W` in `ℂ^N` with a holomorphic chart `Φ : W → Φ(W)` (open image, holomorphic
inverse `Ψ`) straightening `U ∩ W` to a piece of a complex linear subspace `L`. -/
def IsSmooth {N : ℕ} (U : Set (CN N)) : Prop :=
  ∀ p ∈ U, ∃ W : Set (CN N), IsOpen W ∧ p ∈ W ∧
    ∃ Φ Ψ : CN N → CN N, DifferentiableOn ℂ Φ W ∧ IsOpen (Φ '' W) ∧
      DifferentiableOn ℂ Ψ (Φ '' W) ∧ (∀ z ∈ W, Ψ (Φ z) = z) ∧
      ∃ L : Submodule ℂ (CN N), Φ '' (U ∩ W) = (L : Set (CN N)) ∩ Φ '' W

/-- A bounded symmetric domain in `ℂ^k`: a bounded domain (nonempty connected open set) with,
at every point `p`, a holomorphic involution `s` of `D` having `p` as an isolated fixed point. -/
def IsBoundedSymmetricDomain {k : ℕ} (D : Set (CN k)) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    ∀ p ∈ D, ∃ s : CN k → CN k, Set.MapsTo s D D ∧ DifferentiableOn ℂ s D ∧
      (∀ z ∈ D, s (s z) = z) ∧ s p = p ∧
      ∃ O ∈ 𝓝 p, ∀ z ∈ O ∩ D, s z = z → z = p

/-- Theorem 1.1. -/
theorem reading_main {N : ℕ} (V : Set (CN N)) (hV : IsAffineVariety V)
    (U : Set (CN N)) (hUV : U ⊆ V) (hUopen : ∃ O : Set (CN N), IsOpen O ∧ U = O ∩ V)
    (hne : U.Nonempty) (hconn : IsConnected U) (hsa : IsSemialgebraic U)
    (hbdd : Bornology.IsBounded U)
    (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [MulAction Γ U]
    (hbihol : ActsByBiholomorphisms U Γ) [ProperSMul Γ U]
    [CompactSpace (Quotient (MulAction.orbitRel Γ U))] :
    IsSmooth U ∧ ∃ k : ℕ, ∃ D : Set (CN k), IsBoundedSymmetricDomain D ∧ Biholomorphic U D :=
  sorry

end ReaderA

/-
Ambiguities and choices (reader A).

1. Affine variety: "reduced complex algebraic set with a fixed closed algebraic embedding into
   some ℂ^N" is modelled as a subset `V ⊆ ℂ^N` that is the common zero locus of some set of
   complex polynomials (finitely many suffice by Hilbert's basis theorem). No irreducibility is
   assumed (the text does not ask for it). Reducedness is automatic for a set.
2. Semialgebraic: an inductive predicate generated by `{P(Re z, Im z) = 0}` and
   `{P(Re z, Im z) > 0}` for `P ∈ ℝ[x_1..x_N, y_1..y_N]`, closed under complement, union and
   intersection; inductive generation means exactly finite Boolean combinations. Other
   inequalities (`≥`, `≠`, `<`) are Boolean combinations of these.
3. "Open subset of V in the complex-space topology": `U = O ∩ V` with `O` open in `ℂ^N`
   (subspace topology); `U ⊆ V` is then redundant but kept. Bounded: `Bornology.IsBounded` in
   `ℂ^N` (sup norm; any norm gives the same bounded sets), i.e. in the fixed embedding.
   Nonempty and connected are separate hypotheses (`IsConnected` already includes nonempty).
4. Holomorphic maps on the possibly singular `U`: locally restrictions of maps that are complex
   Fréchet differentiable (`DifferentiableOn ℂ`, i.e. holomorphic) on open subsets of the
   ambient `ℂ^N`. This is the standard notion of holomorphic map on a reduced complex space
   embedded in `ℂ^N`; it is my choice, the text gives no definition. For open `A` it agrees
   with `DifferentiableOn ℂ` on `A`.
5. Group of biholomorphisms: modelled as an abstract group `Γ` with a `MulAction` on (the
   subtype) `U` in which each element acts holomorphically; bijectivity and holomorphy of the
   inverse come from the group structure. The action is not required to be faithful (a
   slightly more general statement than "Γ ≤ Aut(U)"; properness forces a finite kernel).
6. Properly discontinuous = "properness of the action when Γ has the discrete topology":
   `[TopologicalSpace Γ] [DiscreteTopology Γ] [ProperSMul Γ U]`, Mathlib's Bourbaki-proper
   action (the map `Γ × U → U × U`, `(γ, x) ↦ (γx, x)` is a proper map). Finite stabilizers are
   allowed (nothing excludes them).
7. Compact quotient: `CompactSpace` of the orbit quotient `U/Γ` with the quotient topology.
8. Smoothness of `U`: `U` is a complex submanifold of `ℂ^N` (locally biholomorphically
   straightened to a linear subspace). Dimension is not fixed in the definition; it is locally
   constant, hence constant on the connected `U`. The zero-dimensional case is allowed
   (`L = 0`).
9. Bounded symmetric domain: a bounded, open, connected (hence nonempty) `D ⊆ ℂ^k` for some
   `k` ("a complex vector space" read as finite dimensional, identified with `ℂ^k`), such that
   at each point `p ∈ D` there is a holomorphic map `s : D → D` with `s ∘ s = id` on `D`,
   `s p = p`, and `p` isolated among fixed points of `s`. `s` is given as a map on `ℂ^k` that
   maps `D` into `D`; its values off `D` are irrelevant. `k = 0` gives the one-point domain,
   matching the text's zero-dimensional case.
10. Biholomorphic to a bounded symmetric domain: a bijection `U ≃ D` holomorphic in both
    directions in the sense of item 4.
11. No junk values are used: no division, subtraction on ℕ, `sSup`/`sInf`, logs, `deriv` or
    integrals appear; differentiability is always asserted, never inferred from `fderiv`.
-/

-- ===== reader B: runs/2026-12-02T0428Z/O/symdomains/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T0428Z/O/symdomains/C/reading.lean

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
