import Mathlib

open Cardinal Ordinal

namespace ReaderB

universe u

/-!
Reader B, O138.  Set-sized structures are modelled as subsets of one ambient
type of "elements" `Elt := Ordinal.{u}` (a type of size univ, so every small
cardinal fits), with a Smallness field.  This makes "substructure",
"union of a chain" and "closure under isomorphism" literal, as in the text.
-/

/-- A finitary relational language: a type of symbols with arities. -/
structure Lang where
  Sym : Type (u + 1)
  arity : Sym → ℕ
  small : Small.{u} Sym

/-- Ambient elements. -/
abbrev Elt := Ordinal.{u}

/-- A set-sized structure: a small subset of the ambient type, with interpretations. -/
structure Str (τ : Lang.{u}) where
  dom : Set Elt.{u}
  small : Small.{u} dom
  rel : ∀ s : τ.Sym, (Fin (τ.arity s) → dom) → Prop

variable {τ : Lang.{u}}

/-- Isomorphism of structures. -/
def IsIso (M N : Str τ) (f : M.dom ≃ N.dom) : Prop :=
  ∀ (s : τ.Sym) (t : Fin (τ.arity s) → M.dom), M.rel s t ↔ N.rel s (fun i => f (t i))

/-- `M` is a τ-substructure of `N`. -/
def IsSub (M N : Str τ) : Prop :=
  ∃ h : M.dom ⊆ N.dom, ∀ (s : τ.Sym) (t : Fin (τ.arity s) → M.dom),
    M.rel s t ↔ N.rel s (fun i => ⟨(t i).1, h (t i).2⟩)

/-- Cardinality of a structure, as a cardinal of the universe `u+1`. -/
noncomputable def Str.card (M : Str τ) : Cardinal.{u + 1} := Cardinal.mk M.dom

/-- Cardinality of a set of elements. -/
noncomputable def setCard (B : Set Elt.{u}) : Cardinal.{u + 1} := Cardinal.mk B

/-- Cardinal of the language. -/
noncomputable def Lang.card (τ : Lang.{u}) : Cardinal.{u + 1} := Cardinal.mk τ.Sym

/-- Downward Löwenheim–Skolem with parameter `θ`, relative to `(C, le)`. -/
def LSProp (C : Set (Str τ)) (le : Str τ → Str τ → Prop) (θ : Cardinal.{u + 1}) : Prop :=
  ∀ M ∈ C, ∀ B : Set Elt.{u}, B ⊆ M.dom →
    ∃ N, le N M ∧ B ⊆ N.dom ∧ N.card ≤ setCard B + θ

/-- Abstract elementary class, axioms as printed (Definition aec:definition). -/
structure IsAEC (C : Set (Str τ)) (le : Str τ → Str τ → Prop) : Prop where
  le_mem : ∀ M N, le M N → M ∈ C ∧ N ∈ C
  refl : ∀ M ∈ C, le M M
  trans : ∀ M N P, le M N → le N P → le M P
  antisymm : ∀ M N, le M N → le N M → M = N
  -- (1) isomorphisms and substructures
  iso_closed : ∀ M ∈ C, ∀ N : Str τ, ∀ f : M.dom ≃ N.dom, IsIso M N f → N ∈ C
  le_sub : ∀ M N, le M N → IsSub M N
  le_iso : ∀ (M N N' M' : Str τ) (f : N.dom ≃ N'.dom), IsIso N N' f → le M N →
    IsSub M' N' → M'.dom = {x | ∃ y : N.dom, y.1 ∈ M.dom ∧ (f y).1 = x} → le M' N'
  -- (2) coherence
  coherence : ∀ M₀ M₁ M₂, IsSub M₀ M₁ → le M₀ M₂ → le M₁ M₂ → le M₀ M₁
  -- (3) unions and smoothness, every nonzero ordinal length
  union_mem : ∀ (γ : Ordinal.{u}), γ ≠ 0 → ∀ (M : (Ordinal.ToType γ) → Str τ),
    (∀ i j, i ≤ j → le (M i) (M j)) → ∀ U : Str τ,
    U.dom = ⋃ i, (M i).dom → (∀ i, IsSub (M i) U) → U ∈ C
  union_le : ∀ (γ : Ordinal.{u}), γ ≠ 0 → ∀ (M : (Ordinal.ToType γ) → Str τ),
    (∀ i j, i ≤ j → le (M i) (M j)) → ∀ U : Str τ,
    U.dom = ⋃ i, (M i).dom → (∀ i, IsSub (M i) U) → ∀ i, le (M i) U
  smooth : ∀ (γ : Ordinal.{u}), γ ≠ 0 → ∀ (M : (Ordinal.ToType γ) → Str τ),
    (∀ i j, i ≤ j → le (M i) (M j)) → ∀ U : Str τ,
    U.dom = ⋃ i, (M i).dom → (∀ i, IsSub (M i) U) → ∀ N ∈ C, (∀ i, le (M i) N) → le U N
  -- (4) downward Löwenheim–Skolem: some infinite θ ≥ |τ| + ℵ₀
  ls : ∃ θ : Cardinal.{u + 1}, ℵ₀ ≤ θ ∧ τ.card + ℵ₀ ≤ θ ∧ LSProp C le θ

/-- The set of admissible LS parameters (infinite, ≥ |τ|+ℵ₀, with the property).
`LS(K)` is stated as `IsLeast (LSSet C le) θ`, never as an `sInf`. -/
def LSSet (C : Set (Str τ)) (le : Str τ → Str τ → Prop) : Set Cardinal.{u + 1} :=
  {θ | ℵ₀ ≤ θ ∧ τ.card + ℵ₀ ≤ θ ∧ LSProp C le θ}

/-- Isomorphic structures. -/
def Iso (M N : Str τ) : Prop := ∃ f : M.dom ≃ N.dom, IsIso M N f

/-- A cardinal is set-sized. -/
def SetSized (κ : Cardinal.{u + 1}) : Prop := κ < Cardinal.univ.{u, u + 1}

/-- Categorical in `κ`, including existence: `I(K, κ) = 1`. -/
def Categorical (C : Set (Str τ)) (κ : Cardinal.{u + 1}) : Prop :=
  (∃ M ∈ C, M.card = κ) ∧ ∀ M ∈ C, ∀ N ∈ C, M.card = κ → N.card = κ → Iso M N

/-- Two nonisomorphic models of cardinality κ. -/
def TwoNonIso (C : Set (Str τ)) (κ : Cardinal.{u + 1}) : Prop :=
  ∃ M ∈ C, ∃ N ∈ C, M.card = κ ∧ N.card = κ ∧ ¬ Iso M N

/-- The function `h(κ) = ℶ_{(2^κ)^+}`; the successor cardinal is identified with its
initial ordinal by `Cardinal.ord`. -/
noncomputable def hanf (κ : Cardinal.{u + 1}) : Cardinal.{u + 1} :=
  ℶ_ (Order.succ ((2 : Cardinal.{u + 1}) ^ κ)).ord

/-- Continuum hypothesis (in the universe `u+1` of cardinals). -/
def CHyp : Prop := (2 : Cardinal.{u + 1}) ^ (ℵ₀ : Cardinal.{u + 1}) = ℵ_ 1

/-- `Λ = ℶ_{(2^{ℵ₁})^+}`. -/
noncomputable def bigLambda : Cardinal.{u + 1} :=
  ℶ_ (Order.succ ((2 : Cardinal.{u + 1}) ^ ℵ_ 1)).ord

/-- Theorem thm:main. -/
theorem readingMain (hCH : CHyp.{u}) :
    ∃ (τ : Lang.{u}) (_ : Countable τ.Sym) (C : Set (Str τ))
      (le : Str τ → Str τ → Prop), IsAEC C le ∧
      (IsLeast (LSSet C le) ℵ₀ ∧
        -- (ii) two nonisomorphic models of cardinality ℶ_{ω₂} = H(K)
        TwoNonIso C (ℶ_ (ω_ 2)) ∧ (∀ θ, IsLeast (LSSet C le) θ → ℶ_ (ω_ 2) = hanf θ) ∧
        -- (iii) categorical in every μ ≥ Λ (set-sized μ)
        ∀ μ, bigLambda ≤ μ → SetSized μ → Categorical C μ) := sorry

/-- The "in particular": λ = Λ⁺ > H(K) is a categoricity cardinal, downward transfer to
H(K) fails. -/
theorem readingInParticular (hCH : CHyp.{u}) :
    ∃ (τ : Lang.{u}) (_ : Countable τ.Sym) (C : Set (Str τ))
      (le : Str τ → Str τ → Prop), IsAEC C le ∧
      ∀ θ, IsLeast (LSSet C le) θ →
        hanf θ < Order.succ bigLambda ∧ Categorical C (Order.succ bigLambda) ∧
        ¬ Categorical C (hanf θ) := sorry

/-- eq:target for AECs in a language of the given kind. -/
def Target (τ : Lang.{u}) : Prop :=
  ∀ (C : Set (Str τ)) (le : Str τ → Str τ → Prop), IsAEC C le →
    ∀ θ, IsLeast (LSSet C le) θ →
      (∃ l, hanf θ ≤ l ∧ SetSized l ∧ Categorical C l) →
        ∀ μ, hanf θ ≤ μ → SetSized μ → Categorical C μ

/-- Under CH, eq:target fails for AECs in countable relational languages. -/
theorem readingTargetFailsCountable (hCH : CHyp.{u}) :
    ¬ ∀ (τ : Lang.{u}), Countable τ.Sym → Target τ := sorry

/-- Under CH, eq:target fails for all AECs (weaker consequence). -/
theorem readingTargetFailsAll (hCH : CHyp.{u}) :
    ¬ ∀ τ : Lang.{u}, Target τ := sorry

/-! Corollary cor:consistency (Con(ZFC)) is not stated: Mathlib has no
first-order theory ZFC with a provability/consistency predicate tied to
this formalization's `Cardinal`/`Ordinal` notions, and Con statements about
Lean's own foundations are not expressible inside Lean.  The internal part
"CH implies Θ and ¬Φ" is `readingMain`/`readingTargetFailsCountable`. -/

/-
AMBIGUITIES AND CHOICES.
* Language: `Lang` has symbols `Sym : Type (u+1)` (with Small.{u}), arities `ℕ`
  (finitary), relations only; |τ| = `#Sym`; countable = `Countable Sym`.
* Structures live in universe `u`: subsets of `Ordinal.{u}` that are `Small.{u}`;
  cardinals are in `Cardinal.{u+1}`; set-sized cardinal = below `Cardinal.univ`.
  Categoricity claims for all μ ≥ Λ are restricted to set-sized μ (otherwise existence
  is impossible).  Empty structures are allowed (dom may be empty).
* Iso closure: both objects (`iso_closed`) and ≤_K (`le_iso`: image structure is any
  substructure M' of N' with the image domain).  Partial order on C: `le_mem`,
  refl on C, trans, antisymm (Str equality).
* Chains: indexed by `(Ordinal.ToType γ)`, increasing under `le` for `i ≤ j`; the union is a
  structure U with domain the union and each M i a substructure of U (determines U).
* LS(K): `IsLeast (LSSet ..) θ`, no sInf; LSSet requires infinite and ≥ |τ|+ℵ₀.
  H(K) = hanf θ for the least θ.  (ii) as printed: ℶ_{ω₂} = H(K).
* hanf: ℶ over initial ordinal of the successor cardinal (`Order.succ` then `.ord`).
* CH: 2^ℵ₀ = ℵ₁ in Cardinal.{u+1}.
* "Two nonisomorphic models" and Categorical (existence included) as in the text.
* Target quantifies over all AECs over the given language; downward-transfer
  failure and "for all AECs" read as the negation of ∀τ Target τ.
* Con(ZFC): not stated, see above.
* Junk avoided: no sInf/Nat.card; all cardinals are genuine; Cardinal.pow is fine.
-/

end ReaderB
