import Mathlib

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
