import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Reader A: O138, a CH obstruction to a prescribed categoricity threshold

Blind reading of `chobstruction/sources/chobstruction.tex`.

Set-sized structures are modelled literally as sets: the universe of elements is `ZFSet.{u}`,
the carrier of a structure is a ZF set, and a relation symbol of arity `n` is interpreted as a
set of `n`-tuples of members of the carrier. Being a substructure is then literal inclusion of
carriers, unions of chains are literal unions, and a class of structures is a `Set` of such
structures (a class of sets). Languages are finitary relational languages with symbols in
`Type u`, so they are set-sized relative to `ZFSet.{u}`; cardinals are `Cardinal.{u}`.
-/

namespace ReaderA

universe u

open Cardinal Ordinal

/-! ## Languages and structures -/

/-- A finitary relational language: a set-sized type of relation symbols, each with a finite
arity. -/
structure RelLanguage where
  Sym : Type u
  arity : Sym → ℕ

/-- `|τ|`, the cardinality of the language (number of symbols). -/
def RelLanguage.card (τ : RelLanguage.{u}) : Cardinal.{u} := #τ.Sym

/-- The language is countable (countable includes finite). -/
def RelLanguage.IsCountable (τ : RelLanguage.{u}) : Prop := τ.card ≤ ℵ₀

/-- A set-sized `τ`-structure: a ZF set as underlying set `|M|`, and for each relation symbol
`R` the set of tuples (from `|M|`) satisfying `R`. -/
structure RStr (τ : RelLanguage.{u}) where
  carrier : ZFSet.{u}
  rel : (R : τ.Sym) → Set (Fin (τ.arity R) → ZFSet.{u})
  rel_sub : ∀ (R : τ.Sym) (t : Fin (τ.arity R) → ZFSet.{u}), t ∈ rel R → ∀ i, t i ∈ carrier

variable {τ : RelLanguage.{u}}

/-- `‖M‖`, the cardinality of the underlying set. -/
def RStr.card (M : RStr τ) : Cardinal.{u} := M.carrier.card

/-- `M` is a `τ`-substructure of `N`: `|M| ⊆ |N|` and each relation of `M` is the restriction
of the corresponding relation of `N` to `|M|`. -/
def IsSubstr (M N : RStr τ) : Prop :=
  M.carrier ⊆ N.carrier ∧
    ∀ (R : τ.Sym) (t : Fin (τ.arity R) → ZFSet.{u}),
      t ∈ M.rel R ↔ (t ∈ N.rel R ∧ ∀ i, t i ∈ M.carrier)

/-- A `τ`-isomorphism `f : M ≅ N`: a bijection of underlying sets preserving and reflecting
every relation. -/
structure Iso (M N : RStr τ) where
  toEquiv : {x // x ∈ M.carrier} ≃ {x // x ∈ N.carrier}
  map_rel : ∀ (R : τ.Sym) (t : Fin (τ.arity R) → {x // x ∈ M.carrier}),
    ((fun i => (t i).1) ∈ M.rel R) ↔ ((fun i => (toEquiv (t i)).1) ∈ N.rel R)

/-- `M'` is the image `f[M]` of a substructure `M` of `N` under `f : N ≅ N'`: the substructure of
`N'` whose underlying set is the image of `|M|`. -/
def IsImageUnder {M N N' : RStr τ} (f : Iso N N') (M' : RStr τ) : Prop :=
  IsSubstr M' N' ∧
    ∀ y : ZFSet.{u}, y ∈ M'.carrier ↔
      ∃ x : {x // x ∈ N.carrier}, x.1 ∈ M.carrier ∧ (f.toEquiv x).1 = y

/-- `U` is the union of the family `(M i)`: underlying set and relations are the unions. -/
def IsUnionOf {ι : Type*} (M : ι → RStr τ) (U : RStr τ) : Prop :=
  (∀ x : ZFSet.{u}, x ∈ U.carrier ↔ ∃ i, x ∈ (M i).carrier) ∧
    ∀ (R : τ.Sym) (t : Fin (τ.arity R) → ZFSet.{u}), t ∈ U.rel R ↔ ∃ i, t ∈ (M i).rel R

/-! ## Abstract elementary classes (aec:definition) -/

/-- The downward Löwenheim–Skolem property with parameter `θ` (clause (4) without the
lower bounds on `θ`): every subset `A` of a model lies in a strong substructure of size at most
`|A| + θ`. Subsets of `|M|` are ZF sets (separation), so `|A|` is `ZFSet.card A`. -/
def LSProp (C : Set (RStr τ)) (le : RStr τ → RStr τ → Prop) (θ : Cardinal.{u}) : Prop :=
  ∀ M ∈ C, ∀ A : ZFSet.{u}, A ⊆ M.carrier →
    ∃ N : RStr τ, le N M ∧ A ⊆ N.carrier ∧ N.card ≤ A.card + θ

/-- An abstract elementary class `K = (𝒞, ≤_K)` in the language `τ`. -/
structure AEC (τ : RelLanguage.{u}) where
  /-- the class `𝒞` of models -/
  C : Set (RStr τ)
  /-- the strong-substructure relation `≤_K` -/
  le : RStr τ → RStr τ → Prop
  /-- `≤_K` is a relation on `𝒞` ... -/
  le_mem : ∀ M N, le M N → M ∈ C ∧ N ∈ C
  /-- ... which is a partial order on `𝒞` -/
  le_refl : ∀ M ∈ C, le M M
  le_antisymm : ∀ M N, le M N → le N M → M = N
  le_trans : ∀ M N P, le M N → le N P → le M P
  /-- (1) closure under `τ`-isomorphisms -/
  iso_closed : ∀ M N, M ∈ C → Nonempty (Iso M N) → N ∈ C
  /-- (1) `M ≤_K N` implies `M` is a `τ`-substructure of `N` -/
  le_substr : ∀ M N, le M N → IsSubstr M N
  /-- (1) if `f : N ≅ N'` and `M ≤_K N` then `f[M] ≤_K N'` -/
  le_iso : ∀ (M N N' : RStr τ) (f : Iso N N'), le M N → ∃ M', IsImageUnder (M := M) f M' ∧ le M' N'
  /-- (2) coherence -/
  coherence : ∀ M₀ M₁ M₂, IsSubstr M₀ M₁ → le M₀ M₂ → le M₁ M₂ → le M₀ M₁
  /-- (3) unions of chains of every nonzero ordinal length, and smoothness -/
  union_chain : ∀ (γ : Ordinal.{u}), γ ≠ 0 → ∀ (M : Set.Iio γ → RStr τ),
    (∀ i, M i ∈ C) → (∀ i j, i < j → le (M i) (M j)) →
      ∃ U : RStr τ, IsUnionOf M U ∧ U ∈ C ∧ (∀ i, le (M i) U) ∧
        (∀ N ∈ C, (∀ i, le (M i) N) → le U N)
  /-- (4) downward Löwenheim–Skolem property -/
  dls : ∃ θ : Cardinal.{u}, ℵ₀ ≤ θ ∧ τ.card + ℵ₀ ≤ θ ∧ LSProp C le θ

variable (K : AEC τ)

/-- `θ` witnesses clause (4): an infinite cardinal `≥ |τ| + ℵ₀` with the LS property. -/
def AEC.IsLSCandidate (θ : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ θ ∧ τ.card + ℵ₀ ≤ θ ∧ LSProp K.C K.le θ

/-- `LS(K)`, the least such infinite cardinal. The set is nonempty by `K.dls`, and cardinals are
well-ordered, so `sInf` is attained (no junk value). -/
noncomputable def AEC.LS : Cardinal.{u} := sInf {θ | K.IsLSCandidate θ}

/-- Categoricity in `κ` (with existence): there is a model of cardinality `κ`, and any two models
of cardinality `κ` are isomorphic; i.e. `I(K, κ) = 1`. -/
def AEC.Categorical (κ : Cardinal.{u}) : Prop :=
  (∃ M ∈ K.C, M.card = κ) ∧ ∀ M ∈ K.C, ∀ N ∈ K.C, M.card = κ → N.card = κ → Nonempty (Iso M N)

/-- `K` has at least two nonisomorphic models of cardinality `κ`. -/
def AEC.TwoNonIso (κ : Cardinal.{u}) : Prop :=
  ∃ M ∈ K.C, ∃ N ∈ K.C, M.card = κ ∧ N.card = κ ∧ IsEmpty (Iso M N)

/-! ## Cardinal arithmetic -/

/-- `h(κ) = ℶ_{(2^κ)^+}`: `(2^κ)^+` is the cardinal successor `Order.succ`, turned into its
initial ordinal by `Cardinal.ord`; Mathlib's `beth` starts at `ℶ_0 = ℵ₀`. -/
noncomputable def h (κ : Cardinal.{u}) : Cardinal.{u} :=
  ℶ_ (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord

/-- `H(K) = h(LS(K))`. -/
noncomputable def AEC.H : Cardinal.{u} := h K.LS

/-- `Λ = ℶ_{(2^{ℵ₁})^+}`. -/
noncomputable def bigLambda : Cardinal.{u} := ℶ_ (Order.succ ((2 : Cardinal.{u}) ^ ℵ₁)).ord

/-- The continuum hypothesis `2^{ℵ₀} = ℵ₁` (stated in the cardinals of universe `u`). -/
def CH : Prop := (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁

/-- The prescribed-threshold transfer (eq:target) for one AEC `K`. -/
def AEC.PrescribedTransfer : Prop :=
  (∃ lam : Cardinal.{u}, K.H ≤ lam ∧ K.Categorical lam) → ∀ μ : Cardinal.{u}, K.H ≤ μ → K.Categorical μ

/-! ## Claims -/

/-- Theorem thm:main. Under CH there is an AEC in a countable finitary relational language with
(i) `LS(K) = ℵ₀`, (ii) two nonisomorphic models of cardinality `ℶ_{ω₂} = H(K)`, and
(iii) categoricity in every `μ ≥ Λ`. -/
theorem reading_thm_main (hCH : CH.{u}) :
    ∃ (τ : RelLanguage.{u}) (K : AEC τ), τ.IsCountable ∧
      K.LS = ℵ₀ ∧
      (ℶ_ (ω_ 2) = K.H ∧ K.TwoNonIso (ℶ_ (ω_ 2))) ∧
      ∀ μ : Cardinal.{u}, bigLambda.{u} ≤ μ → K.Categorical μ := sorry

/-- The "in particular" sentence: for such a `K`, `λ = Λ⁺ > H(K)` is a categoricity cardinal and
categoricity does not transfer down to `H(K)`. -/
theorem reading_thm_main_in_particular (hCH : CH.{u}) :
    ∃ (τ : RelLanguage.{u}) (K : AEC τ), τ.IsCountable ∧ K.LS = ℵ₀ ∧
      K.H < Order.succ bigLambda.{u} ∧
      K.Categorical (Order.succ bigLambda.{u}) ∧
      ¬ K.Categorical K.H := sorry

/-- Under CH, the prescribed-threshold transfer (eq:target) fails for AECs in countable
(relational) languages. -/
theorem reading_not_target_countable (hCH : CH.{u}) :
    ¬ ∀ (τ : RelLanguage.{u}) (K : AEC τ), τ.IsCountable → K.PrescribedTransfer := sorry

/-- Under CH, the prescribed-threshold transfer (eq:target) fails for AECs in general. -/
theorem reading_not_target_all (hCH : CH.{u}) :
    ¬ ∀ (τ : RelLanguage.{u}) (K : AEC τ), K.PrescribedTransfer := sorry

end ReaderA

/-
Ambiguities and choices (Reader A).

1. Structures and universe. "Set-sized structures": the carrier of a structure is a `ZFSet.{u}`
   and relations are sets of tuples of `ZFSet`s lying in the carrier (`rel_sub`). This makes
   "τ-substructure" literal inclusion, `f[M]` a literal image and unions of chains literal unions,
   as the definition is printed; a class of structures is a `Set (RStr τ)` (a class of sets). Two
   structures with the same carrier and relations are equal in Lean, so `≤_K` being a partial
   order (antisymmetry) is the usual one. Cardinals are `Cardinal.{u}`; `‖M‖ = ZFSet.card`, and a
   subset `A ⊆ |M|` is taken as a ZF set (by separation every subset of a set is one), so `|A|` is
   `ZFSet.card A`. Ordinals indexing chains are `Ordinal.{u}`, matching von Neumann ordinals of
   `ZFSet.{u}`.

2. Language. The excerpt's AEC definition allows any set-sized finitary language; Theorem
   thm:main is about a relational one. I formalize only relational languages (symbols in
   `Type u` with arities in `ℕ`). `|τ|` is the number of symbols; "countable" is `|τ| ≤ ℵ₀`
   (includes finite). For the negation of eq:target this restriction is harmless: a relational
   counterexample is a counterexample in any wider class, so `reading_not_target_all` over
   relational languages implies the statement for arbitrary finitary languages.

3. Isomorphisms: a bijection of carriers preserving and reflecting each relation. Closure of the
   class under isomorphisms: `M ∈ 𝒞`, `M ≅ N` ⇒ `N ∈ 𝒞`. Closure of `≤_K` under isomorphisms:
   `f[M]` is the substructure of `N'` on `f''|M|`; I assert it exists and is `≤_K N'` (`∃ M'`).
   Since a substructure is determined by its carrier, `∃` and `∀` agree; `∃` also avoids a
   vacuous axiom if the image were not representable (it is, by replacement).

4. Unions: for every nonzero `γ` and every chain `(M_i : i < γ)` with all `M_i ∈ 𝒞` and
   `i < j ⇒ M_i ≤_K M_j`, there is the union `U` (characterized extensionally by `IsUnionOf`, so
   unique) with `U ∈ 𝒞`, `M_i ≤_K U`, and smoothness. I added `∀ i, M i ∈ C` explicitly because for
   `γ = 1` the condition `i < j` is empty and the chain must still consist of models.

5. Downward LS: "an infinite cardinal θ ≥ |τ| + ℵ₀" is `ℵ₀ ≤ θ ∧ τ.card + ℵ₀ ≤ θ` (the first
   conjunct is redundant but printed). `N ≤_K M`, `A ⊆ |N|`, `‖N‖ ≤ |A| + θ`.

6. LS(K): `sInf` of the set of admissible `θ`. Not junk: the set is nonempty by axiom (4) and
   `Cardinal` is well-ordered, so the infimum is the least element. `H(K) = h(LS(K))`.

7. Cardinal successor `κ⁺` is `Order.succ κ` on `Cardinal` (the least strictly larger cardinal);
   used as a beth index it is converted to its initial ordinal by `Cardinal.ord`, as the excerpt
   says. Mathlib's `beth` satisfies `ℶ_0 = ℵ₀` and is the beth hierarchy from `ℵ₀`. `ω₂` is
   `Ordinal.omega 2` (the initial ordinal of `ℵ₂`). `Λ⁺` is `Order.succ Λ`.

8. Categoricity: "I(K, κ) = 1" is rendered as existence plus uniqueness up to isomorphism of
   models of cardinality `κ` (the excerpt says categoricity includes existence). I did not form
   `I(K, κ)` as a cardinal of a quotient of a class (it would live in a higher universe and is
   not needed). "At least two nonisomorphic models of cardinality κ": two models of size `κ` with
   no isomorphism between them.

9. CH: `2^ℵ₀ = ℵ₁` in `Cardinal.{u}`; Lean neither proves nor refutes it, so the theorems are
   stated as implications from CH.

10. thm:main (ii) "ℶ_{ω₂} = H(K)" is stated as the equation `ℶ_ (ω_ 2) = K.H` together with the
   two nonisomorphic models of size `ℶ_ (ω_ 2)`. "In particular": I state it as an existential
   (under CH) of a countable-language AEC with `LS = ℵ₀`, `H(K) < Λ⁺`, categoricity in `Λ⁺`, and
   failure of categoricity in `H(K)` ("downward transfer to H(K) fails" read as: categorical in
   `Λ⁺` but not in `H(K)`).

11. eq:target, for one `K`: if `K` is categorical in some `λ ≥ H(K)` then in every `μ ≥ H(K)`
   (both endpoints included, as the excerpt says). Its refutation under CH is stated twice: for
   AECs in countable languages and for all AECs (relational, cf. 2).

12. Corollary cor:consistency is NOT stated in Lean. It speaks of formal provability in ZFC
   (`ZFC ⊢ CH ⇒ Θ`), of `Con(ZFC)`, `Con(ZFC + Θ)`, `Con(ZFC + ¬Φ)`, and of a first-order
   sentence `Θ` of set theory obtained by expanding the paper's definitions (from Lemma
   col:coding and Definition aec:objects, which are not in the excerpt), and of a family of
   first-order formulations `Φ` of eq:target. Mathlib has no object for the theory ZFC with a
   proof calculus, no arithmetized `Con`, and no translation of Lean statements into sentences of
   set theory; and the sentences `Θ`, `Φ` are not given in the excerpt. The closest Lean content is
   `reading_thm_main` / `reading_not_target_*`, which are Lean theorems of the form `CH → …`,
   i.e. the internal counterpart of `ZFC ⊢ CH ⇒ Θ` and `ZFC ⊢ CH ⇒ ¬Φ`. The metatheoretic
   consistency implications (via Gödel's constructible universe) cannot be expressed.

13. Junk values avoided: no `Nat.card`/`ncard` (cardinals are `Cardinal`), `sInf` only of a set
   shown nonempty by an axiom, no subtraction, no division.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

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

end WrapC
