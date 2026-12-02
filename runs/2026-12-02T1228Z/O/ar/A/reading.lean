import Mathlib

/-!
# Blind reading A of O106: counterexamples to the Auslander–Reiten and Tachikawa conjectures

Two papers: the Auslander–Reiten paper (`auslander.tex`) and the Tachikawa paper
(`tachikawa.tex`). Every definition below is written from the text; Mathlib is used for
fields, algebras, modules, tensor products, the Jacobson radical, simple modules and the
`Ext` groups of the abelian category `ModuleCat`.

The field `k = F_2(q, H_1, H_2)` is `FractionRing (MvPolynomial (Fin 3) (ZMod 2))`: the
variables `X 0, X 1, X 2` play the roles of `q, H_1, H_2`, and they are algebraically
independent over `ZMod 2` by construction (rational function field in three variables).
-/

open CategoryTheory TensorProduct

namespace ReaderA

/-! ## The ground field -/

/-- `k = 𝔽₂(q, H₁, H₂)`, the rational function field in three algebraically independent
variables over `𝔽₂ = ZMod 2`. -/
abbrev kk : Type := FractionRing (MvPolynomial (Fin 3) (ZMod 2))

/-- The three parameters `q, H₁, H₂` (indices `0, 1, 2`) as elements of `kk`. -/
noncomputable def param (j : Fin 3) : kk :=
  algebraMap (MvPolynomial (Fin 3) (ZMod 2)) kk (MvPolynomial.X j)

/-! ## Ext vanishing, projectivity, Gorenstein-projectivity -/

/-- `Ext^i_Λ(M, N) = 0`, using Mathlib's `Ext` in the abelian category `ModuleCat Λ` of
left `Λ`-modules (`Abelian.Ext`, an additive group); "`= 0`" means every element is zero. -/
def ExtVanishes (Λ : Type) [Ring Λ] (M N : Type) [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N] (i : ℕ) : Prop :=
  ∀ e : Abelian.Ext.{0} (ModuleCat.of Λ M) (ModuleCat.of Λ N) i, e = 0

/-- A module is Gorenstein-projective if it is a cokernel in a doubly infinite exact complex
of finite (finitely generated) projectives that remains exact after applying `Hom_Λ(-, Λ)`.
The complex is `⋯ → P n → P (n+1) → ⋯` (indexed by `ℤ`, differential `d n : P n → P (n+1)`). -/
def IsGorensteinProjective (Λ : Type) [Ring Λ] (M : Type) [AddCommGroup M] [Module Λ M] :
    Prop :=
  ∃ (P : ℤ → Type) (_ : ∀ n, AddCommGroup (P n)) (_ : ∀ n, Module Λ (P n))
    (d : ∀ n : ℤ, P n →ₗ[Λ] P (n + 1)),
    -- finite projectives
    (∀ n, Module.Finite Λ (P n) ∧ Module.Projective Λ (P n)) ∧
    -- exactness at every `P (n+1)`
    (∀ n, LinearMap.ker (d (n + 1)) = LinearMap.range (d n)) ∧
    -- exactness of `Hom_Λ(P (n+2), Λ) → Hom_Λ(P (n+1), Λ) → Hom_Λ(P n, Λ)` at the middle
    (∀ n (f : P (n + 1) →ₗ[Λ] Λ),
      f.comp (d n) = 0 ↔ ∃ g : P (n + 1 + 1) →ₗ[Λ] Λ, f = g.comp (d (n + 1))) ∧
    -- `M` is a cokernel in the complex
    ∃ n, Nonempty (M ≃ₗ[Λ] (P (n + 1) ⧸ LinearMap.range (d n)))

/-! ## Radical and simple modules -/

/-- `Λ / rad Λ ≃ k⁸` as `k`-algebras: there is a surjective `k`-algebra map `Λ → k⁸`
whose kernel is the Jacobson radical `rad Λ`. -/
def SemisimpleQuotientIsK8 (k : Type) [Field k] (Λ : Type) [Ring Λ] [Algebra k Λ] : Prop :=
  ∃ φ : Λ →ₐ[k] (Fin 8 → k), Function.Surjective φ ∧ ∀ x, φ x = 0 ↔ x ∈ Ring.jacobson Λ

/-- `rad(Λ)^4 ≠ 0`: the fourth power of the radical, computed as a `k`-submodule of `Λ`
(span of products of four radical elements), is nonzero. -/
def RadFourthNonzero (k : Type) [Field k] (Λ : Type) [Ring Λ] [Algebra k Λ] : Prop :=
  ((Ring.jacobson Λ).restrictScalars k) ^ 4 ≠ ⊥

/-- Eight isomorphism classes of simple (left) modules. -/
def EightSimpleClasses (Λ : Type) [Ring Λ] : Prop :=
  ∃ (S : Fin 8 → Type) (_ : ∀ i, AddCommGroup (S i)) (_ : ∀ i, Module Λ (S i)),
    (∀ i, IsSimpleModule Λ (S i)) ∧
    (∀ i j, Nonempty (S i ≃ₗ[Λ] S j) → i = j) ∧
    ∀ (T : Type) [AddCommGroup T] [Module Λ T], IsSimpleModule Λ T →
      ∃ i, Nonempty (T ≃ₗ[Λ] S i)

/-! ## Extension of scalars -/

section BaseChange

variable {k : Type} [Field k] {Λ : Type} [Ring Λ] [Algebra k Λ]
  {Z : Type} [AddCommGroup Z] [Module k Z] [Module Λ Z] [IsScalarTower k Λ Z]

/-- For a field extension `K / k`, the action of `K ⊗_k Λ` on `K ⊗_k Z`:
`(c ⊗ a) · (c' ⊗ z) = c c' ⊗ a z`. -/
noncomputable def baseChangeRep (K : Type) [Field K] [Algebra k K] :
    (K ⊗[k] Λ) →ₐ[K] Module.End K (K ⊗[k] Z) :=
  Algebra.TensorProduct.lift (Algebra.ofId K (Module.End K (K ⊗[k] Z)))
    ((Module.End.baseChangeHom k K Z).comp (Algebra.lsmul k k Z))
    (fun x _ => Algebra.commutes x _)

/-- The left `K ⊗_k Λ`-module structure on `K ⊗_k Z`. -/
noncomputable abbrev baseChangeModule (K : Type) [Field K] [Algebra k K] :
    Module (K ⊗[k] Λ) (K ⊗[k] Z) :=
  Module.compHom (K ⊗[k] Z) (baseChangeRep (Λ := Λ) (Z := Z) K).toRingHom

end BaseChange

/-! ## Auslander–Reiten paper -/

/-- The conclusions of Theorem 1.1 of the Auslander–Reiten paper for a `k`-algebra `Λ` and
a left `Λ`-module `Z` (`Z` carries its `k`-structure separately). -/
def ARThmConclusions (k : Type) [Field k] (Λ : Type) [Ring Λ] [Algebra k Λ]
    (Z : Type) [AddCommGroup Z] [Module k Z] [Module Λ Z] : Prop :=
  -- sentence 2: finite-dimensional algebra, finite-dimensional nonprojective module,
  -- `Ext^i(Z,Z) = 0 = Ext^i(Z,Λ)` for every integer `i ≥ 1`
  (FiniteDimensional k Λ ∧ FiniteDimensional k Z ∧ ¬ Module.Projective Λ Z ∧
    ∀ i : ℕ, 1 ≤ i → ExtVanishes Λ Z Z i ∧ ExtVanishes Λ Z Λ i) ∧
  -- sentence 3: `Z` is Gorenstein-projective
  IsGorensteinProjective Λ Z ∧
  -- sentence 4: `Λ / rad Λ ≃ k⁸`, eight simple classes, `rad(Λ)^4 ≠ 0`
  (SemisimpleQuotientIsK8 k Λ ∧ EightSimpleClasses Λ ∧ RadFourthNonzero k Λ)

/-- "These conclusions persist after every field extension of `k`": for every field
extension `K / k` (in `Type`), the conclusions hold for the `K`-algebra `K ⊗_k Λ` and the
module `K ⊗_k Z` (with the `K`-structure on the left factor). -/
def ARPersists (k : Type) [Field k] (Λ : Type) [Ring Λ] [Algebra k Λ]
    (Z : Type) [AddCommGroup Z] [Module k Z] [Module Λ Z] [IsScalarTower k Λ Z] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K],
    letI := baseChangeModule (k := k) (Λ := Λ) (Z := Z) K
    ARThmConclusions K (K ⊗[k] Λ) (K ⊗[k] Z)

/-- AR paper, Theorem 1.1, sentences 1–4 (without the persistence sentence). -/
theorem readingAR_thm11 :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kk Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module kk Z) (_ : Module Λ Z) (_ : IsScalarTower kk Λ Z),
      ARThmConclusions kk Λ Z := sorry

/-- AR paper, Theorem 1.1, the persistence sentence on its own: some `k`-algebra and module
whose base changes to every field extension satisfy the conclusions. -/
theorem readingAR_thm11_persistence :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kk Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module kk Z) (_ : Module Λ Z) (_ : IsScalarTower kk Λ Z),
      ARPersists kk Λ Z := sorry

/-- AR paper, Theorem 1.1, every sentence together (same `Λ`, `Z`). Also covers the
abstract's last sentence "Both counterexamples persist after every extension of `k`". -/
theorem readingAR_thm11_full :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kk Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module kk Z) (_ : Module Λ Z) (_ : IsScalarTower kk Λ Z),
      ARThmConclusions kk Λ Z ∧ ARPersists kk Λ Z := sorry

/-- The Auslander–Reiten conjecture (module formulation, eq:arc): over an Artin algebra
`Λ` (finite over a commutative Artinian ring `R` mapping into its centre), a finitely
generated module `M` with `Ext^i_Λ(M, M ⊕ Λ) = 0` for every `i > 0` is projective. -/
def AuslanderReitenConjecture : Prop :=
  ∀ (R : Type) [CommRing R] [IsArtinianRing R] (Λ : Type) [Ring Λ] [Algebra R Λ]
    [Module.Finite R Λ] (M : Type) [AddCommGroup M] [Module Λ M] [Module.Finite Λ M],
    (∀ i : ℕ, 0 < i → ExtVanishes Λ M (M × Λ) i) → Module.Projective Λ M

/-- The Gorenstein-projective conjecture: over an Artin algebra, a finite Gorenstein-projective
module `M` with `Ext^i(M, M) = 0` for every `i > 0` is projective. -/
def GorensteinProjectiveConjecture : Prop :=
  ∀ (R : Type) [CommRing R] [IsArtinianRing R] (Λ : Type) [Ring Λ] [Algebra R Λ]
    [Module.Finite R Λ] (M : Type) [AddCommGroup M] [Module Λ M] [Module.Finite Λ M],
    IsGorensteinProjective Λ M → (∀ i : ℕ, 0 < i → ExtVanishes Λ M M i) →
      Module.Projective Λ M

/-- The Auslander–Reiten conjecture restricted to finite-dimensional algebras over the
field `K` and finite-dimensional modules. -/
def AuslanderReitenConjectureFD (K : Type) [Field K] : Prop :=
  ∀ (Λ : Type) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (M : Type) [AddCommGroup M] [Module K M] [Module Λ M] [IsScalarTower K Λ M]
    [FiniteDimensional K M],
    (∀ i : ℕ, 0 < i → ExtVanishes Λ M (M × Λ) i) → Module.Projective Λ M

/-- The Gorenstein-projective conjecture restricted to finite-dimensional algebras over the
field `K` and finite-dimensional modules. -/
def GorensteinProjectiveConjectureFD (K : Type) [Field K] : Prop :=
  ∀ (Λ : Type) [Ring Λ] [Algebra K Λ] [FiniteDimensional K Λ]
    (M : Type) [AddCommGroup M] [Module K M] [Module Λ M] [IsScalarTower K Λ M]
    [FiniteDimensional K M],
    IsGorensteinProjective Λ M → (∀ i : ℕ, 0 < i → ExtVanishes Λ M M i) →
      Module.Projective Λ M

/-- "Thus both conjectures fail for Artin algebras". -/
theorem readingAR_conjectures_fail :
    ¬ AuslanderReitenConjecture ∧ ¬ GorensteinProjectiveConjecture := sorry

/-- "... including finite-dimensional algebras over an algebraically closed field of
characteristic two". -/
theorem readingAR_conjectures_fail_algClosed_char2 :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K 2 ∧
      ¬ AuslanderReitenConjectureFD K ∧ ¬ GorensteinProjectiveConjectureFD K := sorry

/-- "... one can extend scalars to an algebraic closure of `k`": the same for the
algebraic closure of `kk`. -/
theorem readingAR_conjectures_fail_algebraicClosure :
    ¬ AuslanderReitenConjectureFD (AlgebraicClosure kk) ∧
      ¬ GorensteinProjectiveConjectureFD (AlgebraicClosure kk) := sorry

/-- `G` is a generator of the module category: `Λ` is a quotient of a finite direct sum of
copies of `G`. -/
def IsGenerator (Λ : Type) [Ring Λ] (G : Type) [AddCommGroup G] [Module Λ G] : Prop :=
  ∃ (n : ℕ) (f : (Fin n → G) →ₗ[Λ] Λ), Function.Surjective f

/-- Generator formulation of the Auslander–Reiten conjecture: a finitely generated generator
with no positive self-extensions over an Artin algebra is projective. -/
def AuslanderReitenGeneratorConjecture : Prop :=
  ∀ (R : Type) [CommRing R] [IsArtinianRing R] (Λ : Type) [Ring Λ] [Algebra R Λ]
    [Module.Finite R Λ] (G : Type) [AddCommGroup G] [Module Λ G] [Module.Finite Λ G],
    IsGenerator Λ G → (∀ i : ℕ, 0 < i → ExtVanishes Λ G G i) → Module.Projective Λ G

/-- AR paper: "The generator formulation also fails: `Z ⊕ Λ` is a nonprojective generator
with no positive self-extensions", for the `Λ`, `Z` of Theorem 1.1. -/
theorem readingAR_generator :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kk Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module kk Z) (_ : Module Λ Z) (_ : IsScalarTower kk Λ Z),
      ARThmConclusions kk Λ Z ∧
      IsGenerator Λ (Z × Λ) ∧ ¬ Module.Projective Λ (Z × Λ) ∧
      ∀ i : ℕ, 0 < i → ExtVanishes Λ (Z × Λ) (Z × Λ) i := sorry

/-- The generator formulation fails (as a refutation of the conjecture). -/
theorem readingAR_generator_conjecture_fails : ¬ AuslanderReitenGeneratorConjecture := sorry

/-! ## Tachikawa paper -/

/-- `A` is symmetric: `A ≃ DA = Hom_k(A, k)` as `A`-bimodules, where the bimodule structure
on `DA` is `(a · f · b)(y) = f (b * y * a)`. The isomorphism is required `k`-linear (an
`A`-bimodule isomorphism is automatically `k`-linear since `k` is central). -/
def IsSymmetricAlgebra (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] : Prop :=
  ∃ φ : A ≃ₗ[k] Module.Dual k A, ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)

/-- `M` is self-orthogonal: `Ext^i_A(M, M) = 0` for every integer `i > 0`. -/
def SelfOrthogonal (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∀ i : ℕ, 0 < i → ExtVanishes A M M i

/-- Tachikawa's second conjecture: every finite-dimensional self-orthogonal module over a
finite-dimensional self-injective algebra (over any field) is projective. Self-injective:
`A` is injective as a left module over itself. -/
def TachikawaSecondConjecture : Prop :=
  ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] [FiniteDimensional k A],
    Module.Injective A A →
    ∀ (M : Type) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
      [FiniteDimensional k M], SelfOrthogonal A M → Module.Projective A M

/-- The conclusions of Theorem 1.1 of the Tachikawa paper for `A`, `M` over `k`. -/
def TachikawaThmConclusions (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
    (M : Type) [AddCommGroup M] [Module k M] [Module A M] : Prop :=
  FiniteDimensional k A ∧ IsSymmetricAlgebra k A ∧ FiniteDimensional k M ∧
    ¬ Module.Projective A M ∧ ∀ i : ℕ, 0 < i → ExtVanishes A M M i

/-- Tachikawa paper, Theorem 1.1 (first sentence of the statement). -/
theorem readingT_thm11 :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra kk A) (M : Type) (_ : AddCommGroup M)
      (_ : Module kk M) (_ : Module A M) (_ : IsScalarTower kk A M),
      TachikawaThmConclusions kk A M := sorry

/-- Tachikawa paper, Theorem 1.1: "In particular, Tachikawa's second conjecture is false." -/
theorem readingT_thm11_inParticular : ¬ TachikawaSecondConjecture := sorry

/-- Tachikawa paper, the sentence after Theorem 1.1: the same module satisfies
`Ext^i_A(M, M ⊕ A) = 0` for every `i > 0`, a symmetric counterexample to the
Auslander–Reiten conjecture. -/
theorem readingT_after_thm11 :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra kk A) (M : Type) (_ : AddCommGroup M)
      (_ : Module kk M) (_ : Module A M) (_ : IsScalarTower kk A M),
      TachikawaThmConclusions kk A M ∧ ∀ i : ℕ, 0 < i → ExtVanishes A M (M × A) i := sorry

/-- "Thus Theorem 1.1 also gives a symmetric counterexample to the Auslander–Reiten
conjecture" (as a refutation). -/
theorem readingT_after_thm11_AR_fails : ¬ AuslanderReitenConjecture := sorry

/-- Tachikawa paper, abstract's last sentence, as it applies to Theorem 1.1: the
conclusions persist after every field extension `K / k` (base change `K ⊗_k A`,
`K ⊗_k M`). -/
theorem readingT_abstract_persistence :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra kk A) (M : Type) (_ : AddCommGroup M)
      (_ : Module kk M) (_ : Module A M) (_ : IsScalarTower kk A M),
      TachikawaThmConclusions kk A M ∧
      ∀ (K : Type) [Field K] [Algebra kk K],
        letI := baseChangeModule (k := kk) (Λ := A) (Z := M) K
        TachikawaThmConclusions K (K ⊗[kk] A) (K ⊗[kk] M) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Field `k`. Built as `FractionRing (MvPolynomial (Fin 3) (ZMod 2))`; `q, H₁, H₂` are the
  images of the variables `X 0, X 1, X 2` (`param`), algebraically independent over `ZMod 2`
  by construction. All theorems are stated for this specific field.
* Universes. All algebras, modules, Artinian base rings and field extensions live in `Type`.
  "Every field extension of `k`" is read as every field `K : Type` with `Algebra kk K`.
  The conjectures are stated (and refuted) for `Type`-valued data only.
* Ext. Mathlib's `CategoryTheory.Abelian.Ext.{0}` in the abelian category `ModuleCat.{0} Λ`
  of left `Λ`-modules (the `HasExt` instance comes from `Small.{0} Λ`). "`Ext^i = 0`" is
  `∀ e, e = 0` (equivalently the group is trivial). "For every integer `i ≥ 1`" / "for every
  `i > 0`": `i : ℕ` with `1 ≤ i` / `0 < i`.
* Direct sums `M ⊕ R`, `Z ⊕ Λ` are the product modules `M × R`, `Z × Λ`.
* Finite-dimensional left module: a type with a `k`-module structure, a `Λ`-module structure,
  `IsScalarTower k Λ Z` (the `k`-action is the restriction along `k → Λ`) and
  `FiniteDimensional k Z`. The tower condition is imposed in the existentials, not inside
  the bundled predicates. For base changes, `K ⊗_k Z` has its `K`-structure on the left
  factor; its compatibility with the `K ⊗_k Λ`-action holds by construction and is not
  asserted separately.
* "Finite"/"finitely generated" modules over Artin algebras: `Module.Finite`.
* Artin algebra: `Λ` with `Algebra R Λ` (so `R` maps into the centre of `Λ`), `R`
  commutative Artinian, `Module.Finite R Λ`.
* Projective: `Module.Projective`; nonprojective is its negation.
* Gorenstein-projective: a `ℤ`-indexed cochain complex `d n : P n → P (n+1)` of finitely
  generated projective modules, exact everywhere (`ker d(n+1) = range d(n)`), whose
  `Hom_Λ(-, Λ)` complex is exact everywhere (stated elementwise: a functional on `P(n+1)`
  killing the image of `d n` factors through `d(n+1)`, and conversely), and
  `M ≅ P(n+1) / range d(n)` for some `n`. "A cokernel in" the complex is read as the
  cokernel of one of its differentials. Exactness of the dual complex is a statement about
  abelian groups, so left versus right module structure on `Hom` is irrelevant.
* Radical: `Ring.jacobson Λ` (intersection of maximal left ideals; two-sided for these
  rings). `Λ / rad Λ ≃ k⁸` is stated as a surjective `k`-algebra map `Λ → (Fin 8 → k)`
  whose kernel is exactly the radical (equivalent by the first isomorphism theorem; avoids
  quotients by two-sided ideals). `k⁸` is the product algebra. `rad(Λ)^4 ≠ 0` uses the
  power of the radical viewed as a `k`-submodule of `Λ` (product = span of products); this
  agrees with the ideal power because the radical is a two-sided ideal.
* "so the algebra is split with eight isomorphism classes of simple modules": splitness is
  the statement `Λ / rad Λ ≃ k⁸` itself; the eight classes are stated as eight pairwise
  nonisomorphic simple modules (in `Type`) such that every simple module in `Type` is
  isomorphic to one of them.
* Extension of scalars: the algebra `K ⊗_k Λ` with Mathlib's tensor-product algebra
  structure (`K`-algebra via the left factor), and the module `K ⊗_k Z` with the structure
  given by the `K`-algebra map `K ⊗_k Λ → End_K(K ⊗_k Z)`, `c ⊗ a ↦ c · (id ⊗ (a · -))`
  (`Algebra.TensorProduct.lift`, `Module.End.baseChangeHom`, `Algebra.lsmul`), installed
  with `Module.compHom` via `letI`.
* Persistence: stated on its own (`readingAR_thm11_persistence`: some `Λ`, `Z` whose base
  changes to every `K` satisfy every conclusion) and together with the theorem for the same
  `Λ`, `Z` (`readingAR_thm11_full`), which also covers the abstract's last sentence.
* "Both conjectures fail for Artin algebras": `¬ AuslanderReitenConjecture ∧
  ¬ GorensteinProjectiveConjecture`. "including finite-dimensional algebras over an
  algebraically closed field of characteristic two": some algebraically closed `K` with
  `CharP K 2` for which the finite-dimensional versions of both conjectures fail; also
  stated for the specific field `AlgebraicClosure kk` (the text's route).
* Generator: `Λ` is a surjective image of `G^n` for some `n` (equivalent, `Λ` being
  projective, to `Λ` being a direct summand of `G^n`). The generator formulation of the
  conjecture is a `def` refuted by `¬`; the sentence on `Z ⊕ Λ` is stated for the `Λ`, `Z`
  of Theorem 1.1. "No positive self-extensions": `Ext^i(G, G) = 0` for `i > 0`.
* Symmetric algebra: `A ≃ DA = Hom_k(A, k)` as bimodules with `(a · f · b)(y) = f(b y a)`,
  encoded as a `k`-linear equivalence `φ : A ≃ Dual k A` with `φ(a x b)(y) = φ(x)(b y a)`
  (a bimodule isomorphism is automatically `k`-linear since `k` is central).
* Self-injective (inside Tachikawa's conjecture): `Module.Injective A A` (left
  self-injective; for finite-dimensional algebras left and right agree). The conjecture is
  quantified over all fields `k : Type`.
* "associative unital" algebra and "unital left module": `Ring` and `Module`.
* The Tachikawa abstract's last sentence is applied only to Theorem 1.1 (symmetric,
  finite-dimensional, nonprojective, self-orthogonal persist under `K ⊗_k -`), not to the
  endomorphism-algebra counterexamples to the Nakayama-type conjectures.
* No junk values arise: no subtraction, division, suprema or cardinalities are used.
-/
