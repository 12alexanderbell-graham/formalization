import Mathlib

/-!
Blind reading C of O138: a CH obstruction to a prescribed categoricity threshold.

Language: finitary relational languages are records of relation symbols with natural arities.
Structures live in `Type u` (set-sized carriers). Abstract elementary classes, LS numbers,
the beth-index function h, categoricity, and the claims are stated below; proofs are `sorry`.
Ambiguities and choices are listed in the comment block after the code.
-/

namespace ReaderC

open Cardinal

universe u

/-- A finitary relational language: a set of relation symbols, each with a natural arity. -/
structure RelLang where
  Sym : Type u
  arity : Sym → ℕ

/-- A structure: a set-sized carrier (a type in `Type u`) and an interpretation of each symbol. -/
structure Str (τ : RelLang.{u}) where
  carrier : Type u
  rel : (s : τ.Sym) → (Fin (τ.arity s) → carrier) → Prop

variable {τ : RelLang.{u}}

/-- The induced structure on a subset `S` of `N` (relational language: every subset is a substructure). -/
def induced (N : Str τ) (S : Set N.carrier) : Str τ :=
  { carrier := ↥S
    rel := fun s x => N.rel s (fun i => (x i).1) }

/-- `f` is an isomorphism `M ≅ N` of τ-structures: a bijection preserving and reflecting all relations. -/
def IsoMap (M N : Str τ) (f : M.carrier ≃ N.carrier) : Prop :=
  ∀ (s : τ.Sym) (x : Fin (τ.arity s) → M.carrier), M.rel s x ↔ N.rel s (fun i => f (x i))

/-- Isomorphism of structures. -/
def IsoStr (M N : Str τ) : Prop :=
  ∃ f : M.carrier ≃ N.carrier, IsoMap M N f

/-- `M` is a τ-substructure of `N`: `M` is isomorphic to the induced structure on some subset of `N`. -/
def IsSubStr (M N : Str τ) : Prop :=
  ∃ S : Set N.carrier, IsoStr M (induced N S)

/-- An embedding `M → N`: injective and preserving and reflecting all relations. -/
def IsEmb (M N : Str τ) (e : M.carrier → N.carrier) : Prop :=
  Function.Injective e ∧
    ∀ (s : τ.Sym) (x : Fin (τ.arity s) → M.carrier), M.rel s x ↔ N.rel s (fun i => e (x i))

/-- `‖M‖`, the cardinality of the carrier. -/
noncomputable def card (M : Str τ) : Cardinal.{u} :=
  Cardinal.mk M.carrier

/-- `|τ|`, the number of relation symbols. -/
noncomputable def langCard (τ : RelLang.{u}) : Cardinal.{u} :=
  Cardinal.mk τ.Sym

/-- `U` is the union of the chain `(M i)_{i<γ}`: there are embeddings `E i : M i → U` (for `i < γ`)
with increasing images, whose images cover `U`. (Chain maps are only up to these embeddings.) -/
def IsChainUnion (γ : Ordinal.{u}) (M : Ordinal.{u} → Str τ) (U : Str τ) : Prop :=
  ∃ E : (i : Ordinal.{u}) → (M i).carrier → U.carrier,
    (∀ i, i < γ → IsEmb (M i) U (E i)) ∧
    (∀ i j, i ≤ j → j < γ → ∀ x : (M i).carrier, ∃ y : (M j).carrier, E j y = E i x) ∧
    (∀ v : U.carrier, ∃ i, i < γ ∧ ∃ x : (M i).carrier, E i x = v)

/-- The downward Löwenheim–Skolem property with witness `θ` (an infinite cardinal `≥ |τ| + ℵ₀`). -/
def DLSProp (C : Str τ → Prop) (le : Str τ → Str τ → Prop) (θ : Cardinal.{u}) : Prop :=
  Cardinal.aleph0 ≤ θ ∧ langCard τ + Cardinal.aleph0 ≤ θ ∧
    ∀ M : Str τ, C M → ∀ A : Set M.carrier,
      ∃ N : Str τ, le N M ∧ ∃ S : Set M.carrier, A ⊆ S ∧
        IsoStr N (induced M S) ∧ card N ≤ Cardinal.mk ↥A + θ

/-- An abstract elementary class in the language `τ`: a class `C` of structures and a relation `le`
(`≤_K`) with the axioms of the excerpt. -/
structure AEC (τ : RelLang.{u}) where
  C : Str τ → Prop
  le : Str τ → Str τ → Prop
  -- ≤_K is a partial order on C (antisymmetry read literally, as equality of structures)
  le_C : ∀ M N, le M N → C M ∧ C N
  le_refl : ∀ M, C M → le M M
  le_trans : ∀ M N P, le M N → le N P → le M P
  le_antisymm : ∀ M N, le M N → le N M → M = N
  -- (1) closure under isomorphisms; M ≤_K N gives a substructure; images f[M] of strong substructures
  iso_closed : ∀ M N, C M → IsoStr M N → C N
  le_substr : ∀ M N, le M N → IsSubStr M N
  image_le : ∀ (M N N' : Str τ) (f : N.carrier ≃ N'.carrier), IsoMap N N' f →
    ∀ S : Set N.carrier, IsoStr M (induced N S) → le M N →
      le (induced N' ((⇑f) '' S)) N'
  -- (2) coherence
  coherence : ∀ M₀ M₁ M₂ : Str τ, IsSubStr M₀ M₁ → le M₀ M₂ → le M₁ M₂ → le M₀ M₁
  -- (3) unions and smoothness, for every nonzero ordinal length
  unions_exist : ∀ (γ : Ordinal.{u}) (M : Ordinal.{u} → Str τ), γ ≠ 0 →
    (∀ i j, i < j → j < γ → le (M i) (M j)) → ∃ U : Str τ, IsChainUnion γ M U
  union_props : ∀ (γ : Ordinal.{u}) (M : Ordinal.{u} → Str τ) (U : Str τ), γ ≠ 0 →
    (∀ i j, i < j → j < γ → le (M i) (M j)) → IsChainUnion γ M U →
      C U ∧ (∀ i, i < γ → le (M i) U) ∧
        ∀ N : Str τ, C N → (∀ i, i < γ → le (M i) N) → le U N
  -- (4) downward Löwenheim–Skolem property for some cardinal θ
  dls : ∃ θ : Cardinal.{u}, DLSProp C le θ

/-- `LS(K)` is the least `θ` with the DLS property (`IsLeast` avoids a junk infimum). -/
def IsLS (K : AEC τ) (θ : Cardinal.{u}) : Prop :=
  IsLeast {θ' : Cardinal.{u} | DLSProp K.C K.le θ'} θ

/-- `h(κ) = ℶ_{(2^κ)⁺}`, the successor `(2^κ)⁺` taken as its initial ordinal (`Cardinal.ord`). -/
noncomputable def hfun (κ : Cardinal.{u}) : Cardinal.{u} :=
  Cardinal.beth (Cardinal.ord (Order.succ ((2 : Cardinal.{u}) ^ κ)))

/-- `ℶ_{ω₂}`, with `ω₂` the initial ordinal of `ℵ₂`. -/
noncomputable def betaOmega2 : Cardinal.{u} :=
  Cardinal.beth (Cardinal.ord (Cardinal.aleph 2))

/-- `Λ = ℶ_{(2^{ℵ₁})⁺}`. -/
noncomputable def Lam : Cardinal.{u} :=
  Cardinal.beth (Cardinal.ord (Order.succ ((2 : Cardinal.{u}) ^ Cardinal.aleph 1)))

/-- The continuum hypothesis `2^{ℵ₀} = ℵ₁`. -/
def CH : Prop :=
  (2 : Cardinal.{u}) ^ Cardinal.aleph0.{u} = Cardinal.aleph 1

/-- `K` is categorical in `κ`: a model of size `κ` exists and any two such models are isomorphic. -/
def Categorical (K : AEC τ) (κ : Cardinal.{u}) : Prop :=
  (∃ M : Str τ, K.C M ∧ card M = κ) ∧
    ∀ M N : Str τ, K.C M → K.C N → card M = κ → card N = κ → IsoStr M N

/-- The prescribed-threshold transfer (eq:target) for one AEC `K`. -/
def PrescribedThreshold (K : AEC τ) : Prop :=
  ∀ θ : Cardinal.{u}, IsLS K θ →
    (∃ l : Cardinal.{u}, hfun θ ≤ l ∧ Categorical K l) →
      ∀ μ : Cardinal.{u}, hfun θ ≤ μ → Categorical K μ

/-- The properties (i), (ii), (iii) of Theorem thm:main for an AEC `K`. -/
def MainClaim (K : AEC τ) : Prop :=
  Countable τ.Sym ∧
    IsLS K Cardinal.aleph0.{u} ∧
    hfun.{u} Cardinal.aleph0.{u} = betaOmega2.{u} ∧
    (∃ M N : Str τ, K.C M ∧ K.C N ∧ card M = betaOmega2 ∧ card N = betaOmega2 ∧ ¬ IsoStr M N) ∧
    ∀ μ : Cardinal.{u}, Lam ≤ μ → Categorical K μ

/-- Theorem thm:main: under CH there is an AEC in a countable relational language with (i), (ii), (iii). -/
theorem reading_main (hCH : CH.{u}) :
    ∃ (τ : RelLang.{u}) (K : AEC τ), MainClaim K := sorry

/-- "In particular": Λ⁺ > H(K) is a categoricity cardinal and downward transfer to H(K) fails. -/
theorem reading_in_particular (τ' : RelLang.{u}) (K : AEC τ') (hK : MainClaim K) :
    Categorical K (Order.succ Lam) ∧ hfun Cardinal.aleph0 < Order.succ Lam ∧
      ¬ Categorical K (hfun Cardinal.aleph0) := sorry

/-- Negation under CH of the prescribed-threshold transfer, for AECs in countable relational languages. -/
theorem reading_negation (hCH : CH.{u}) :
    ¬ ∀ (τ' : RelLang.{u}) (K : AEC τ'), Countable τ'.Sym → PrescribedThreshold K := sorry

/-- Negation under CH of the prescribed-threshold transfer, for all AECs (weaker than the countable form). -/
theorem reading_negation_all (hCH : CH.{u}) :
    ¬ ∀ (τ' : RelLang.{u}) (K : AEC τ'), PrescribedThreshold K := sorry

/-! Corollary cor:consistency is not stated: `Con(ZFC)` and the formula Theta (a sentence saying that a
set-coded family of maps defines a particular AEC) would need a formalized provability predicate for
ZFC inside Lean, which is not available here. The unconditional part "CH implies not Phi" for an
arbitrary fixed Phi is the reading_negation statement above. -/

/-
Ambiguities and choices (reading C):
1. Language: `RelLang` records relation symbols `Sym : Type u` with arities `ℕ`, so it is finitary and
   relational by construction. |τ| is `langCard τ = Cardinal.mk τ.Sym`. "Countable language" is `Countable τ.Sym`.
2. Structures: `Str τ` has carrier `Type u` (set-sized) and an interpretation of each symbol as a
   `Prop`-valued relation of arity `arity s`. Models of the class live in `Type u`; cardinalities are
   `Cardinal.{u}`. Functions are absent, so each subset of a structure is a substructure with induced relations.
3. Substructures: literal set-theoretic inclusion is not expressible for bundled types. I use
   `IsSubStr M N := ∃ S, IsoStr M (induced N S)`, i.e. "M is a substructure of N up to the identification
   by an isomorphism", the usual model-theoretic reading. The strong substructure `le` is a free relation
   of the AEC; `le_substr` gives IsSubStr, `image_le` states f[M] as `induced N' (f '' S)` where S is a witness
   that M is isomorphic to the induced structure on S.
4. Antisymmetry of the partial order `≤_K` is read literally as `M = N` (equality of bundled structures).
5. Coherence uses `IsSubStr` for the first hypothesis, as in the excerpt ("M0 is a τ-substructure of M1").
6. Unions: `IsChainUnion γ M U` is a chain-union characterization with embeddings `E i : M i → U`, increasing
   images and covering `U`, instead of literal set-theoretic union. The chain maps are not required to be
   compatible with the chain's `le`-witnesses (a literal compatibility would quantify over arbitrary embeddings).
   The axiom asserts existence of a union (`unions_exist`) and the stated properties of every union
   (`union_props`); "its union U belongs to C" is read for every union U.
7. Smoothness and chains: indexed by `Ordinal.{u}` with `i < γ`, for every nonzero ordinal γ.
8. DLS: `dls` asserts the existence of θ with DLSProp, where `DLSProp` requires θ infinite (`ℵ₀ ≤ θ`) and
   `|τ| + ℵ₀ ≤ θ`; the N of the DLS clause satisfies `N ≤_K M`, `A ⊆ |N|` (via an isomorphism onto an induced
   structure on S ⊇ A) and `‖N‖ ≤ |A| + θ`.
9. LS(K): `IsLS K θ` is `IsLeast {θ' | DLSProp θ'} θ`, the least DLS witness. This avoids `sInf` of an empty
   set. Theorem statements use `IsLS K ℵ₀` for "LS(K) = ℵ₀".
10. Beth: `Cardinal.beth` takes an ordinal index. Successor cardinals are used through `Order.succ` on
    `Cardinal` and then `Cardinal.ord` (the initial ordinal). So `hfun κ = beth (ord (succ (2^κ)))`.
    `ℶ_{ω₂}` is `beth (ord (aleph 2))`. `Λ = beth (ord (succ (2^(aleph 1))))`.
11. CH is `2^ℵ₀ = ℵ₁` (`Cardinal.aleph0`, `Cardinal.aleph 1`), with exponentiation of cardinals.
12. Categoricity: `Categorical K κ` says that there exists a model of size κ in K and that any two models of
    size κ in K are isomorphic. "Two nonisomorphic models of cardinality κ" is `¬ IsoStr M N` with both of size κ.
13. The prescribed-threshold transfer: `PrescribedThreshold K` says that for every LS number θ of K,
    if K is categorical in some l ≥ hfun θ then it is categorical in every μ ≥ hfun θ. The negation is read
    for AECs in countable relational languages (`reading_negation`) and for all AECs (`reading_negation_all`).
    The countable form implies the all-AEC form's negation, so it is the stronger claim.
14. Universes: all languages, structures and cardinals are in universe `u`; the theorems quantify over
    `RelLang.{u}`. No universe-polymorphic leakage was intended.
-/

end ReaderC
