import Mathlib

/-! Target O, run 2026-12-02T1228Z: readers A, B, C of ar, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1228Z/O/ar/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T1228Z/O/ar/B/reading.lean

open TensorProduct CategoryTheory CategoryTheory.Limits

namespace ReaderB

/-! ## The field k = F_2(q, H_1, H_2) -/

/-- `k = 𝔽₂(q, H₁, H₂)` with `q, H₁, H₂` algebraically independent: the fraction field of the
polynomial ring in three variables over `ZMod 2`.  `q = X 0`, `H₁ = X 1`, `H₂ = X 2`. -/
abbrev kF : Type := FractionRing (MvPolynomial (Fin 3) (ZMod 2))

/-! ## Base change of an algebra and of a module along a field extension -/

section BaseChange

variable (k K Λ Z : Type) [CommRing k] [CommRing K] [Algebra k K] [Ring Λ] [Algebra k Λ]
  [AddCommGroup Z] [Module k Z] [Module Λ Z] [IsScalarTower k Λ Z]

/-- The action of `K ⊗[k] Λ` on `K ⊗[k] Z`: `(c ⊗ a) • (c' ⊗ z) = (c c') ⊗ (a • z)`. -/
noncomputable def actHom : K ⊗[k] Λ →ₐ[K] Module.End K (K ⊗[k] Z) :=
  Algebra.TensorProduct.lift (Algebra.ofId K (Module.End K (K ⊗[k] Z)))
    ((Module.End.baseChangeHom k K Z).comp (Algebra.lsmul k k Z : Λ →ₐ[k] Module.End k Z))
    (fun x _ => Algebra.commutes x _)

/-- `K ⊗[k] Z` as a left module over the extended algebra `K ⊗[k] Λ`. -/
noncomputable instance baseChangeModule : Module (K ⊗[k] Λ) (K ⊗[k] Z) :=
  Module.compHom (K ⊗[k] Z) (actHom k K Λ Z).toRingHom

instance baseChangeTower : IsScalarTower K (K ⊗[k] Λ) (K ⊗[k] Z) :=
  ⟨fun c a m => by
    show (actHom k K Λ Z (c • a)) m = c • (actHom k K Λ Z a m)
    rw [map_smul]; rfl⟩

end BaseChange

/-! ## Ext, projective, Gorenstein-projective -/

/-- `Ext^i(M, N) = 0` for every `i ≥ 1`: every element of Mathlib's `Abelian.Ext M N i` in the
abelian category `ModuleCat Λ` is `0`. -/
def ExtVanishing {Λ : Type} [Ring Λ] (M N : ModuleCat.{0} Λ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ x : Abelian.Ext.{0} M N i, x = 0

/-- Gorenstein-projective: `M` is a cokernel in a doubly infinite exact complex
`⋯ → P n → P (n+1) → ⋯` of finitely generated projective modules which stays exact after
applying `Hom_Λ(-, Λ)`. -/
def IsGorensteinProjective (Λ : Type) [Ring Λ] (M : Type) [AddCommGroup M] [Module Λ M] : Prop :=
  ∃ (P : ℤ → Type) (_ : ∀ n, AddCommGroup (P n)) (_ : ∀ n, Module Λ (P n))
    (d : ∀ n : ℤ, P n →ₗ[Λ] P (n + 1)),
    (∀ n, Module.Finite Λ (P n) ∧ Module.Projective Λ (P n)) ∧
    -- exact at every `P (n+1)`
    (∀ n : ℤ, LinearMap.range (d n) = LinearMap.ker (d (n + 1))) ∧
    -- `Hom(-, Λ)` of the complex is exact at every `Hom(P (n+1), Λ)`
    (∀ n : ℤ, ∀ φ : P (n + 1) →ₗ[Λ] Λ, φ.comp (d n) = 0 →
        ∃ ψ : P (n + 1 + 1) →ₗ[Λ] Λ, φ = ψ.comp (d (n + 1))) ∧
    -- `M` is the cokernel of `d n : P n → P (n+1)` for some `n`
    ∃ n : ℤ, Nonempty (M ≃ₗ[Λ] (P (n + 1) ⧸ LinearMap.range (d n)))

/-- The Jacobson radical of `Λ` as a two-sided ideal. -/
noncomputable def rad (Λ : Type) [Ring Λ] : TwoSidedIdeal Λ :=
  TwoSidedIdeal.jacobson ⊥

/-- `Λ / rad Λ` (quotient ring by the radical). -/
abbrev SemisimpleQuotient (Λ : Type) [Ring Λ] : Type := (rad Λ).ringCon.Quotient

/-- `rad(Λ)^4 ≠ 0`: some product of four elements of the radical is nonzero (the fourth power of
the ideal is spanned by such products). -/
def RadFourthNonzero (Λ : Type) [Ring Λ] : Prop :=
  ∃ a b c d : Λ, a ∈ rad Λ ∧ b ∈ rad Λ ∧ c ∈ rad Λ ∧ d ∈ rad Λ ∧ a * b * c * d ≠ 0

/-! ## The data of Theorem 1.1 of the Auslander–Reiten paper -/

/-- The conclusions of Theorem 1.1 (Auslander–Reiten paper) over a field `k`, for a
`k`-algebra `Λ` and a left `Λ`-module `Z` (with compatible `k`-structure). -/
structure ARData (k : Type) [Field k] (Λ : Type) [Ring Λ] [Algebra k Λ]
    (Z : Type) [AddCommGroup Z] [Module Λ Z] [Module k Z] [IsScalarTower k Λ Z] : Prop where
  findimAlg : Module.Finite k Λ
  findimMod : Module.Finite k Z
  nonprojective : ¬ Module.Projective Λ Z
  extSelf : ExtVanishing (ModuleCat.of Λ Z) (ModuleCat.of Λ Z)
  extAlg : ExtVanishing (ModuleCat.of Λ Z) (ModuleCat.of Λ Λ)
  gorensteinProjective : IsGorensteinProjective Λ Z
  split : Nonempty (SemisimpleQuotient Λ ≃ₐ[k] (Fin 8 → k))
  radFourth : RadFourthNonzero Λ

/-- The conclusions persist after the field extension `K / k`: the same conclusions for the
`K`-algebra `K ⊗[k] Λ` and its module `K ⊗[k] Z`. -/
def ARPersists (k : Type) [Field k] (Λ : Type) [Ring Λ] [Algebra k Λ]
    (Z : Type) [AddCommGroup Z] [Module Λ Z] [Module k Z] [IsScalarTower k Λ Z] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], ARData K (K ⊗[k] Λ) (K ⊗[k] Z)

/-- Theorem 1.1, existence sentences (everything except persistence). -/
theorem readingAR_thm_1_1_existence :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kF Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module Λ Z) (_ : Module kF Z) (_ : IsScalarTower kF Λ Z), ARData kF Λ Z := sorry

/-- Theorem 1.1, the persistence sentence on its own: for the constructed `(Λ, Z)` the
conclusions hold after every field extension. -/
theorem readingAR_thm_1_1_persistence :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kF Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module Λ Z) (_ : Module kF Z) (_ : IsScalarTower kF Λ Z), ARPersists kF Λ Z := sorry

/-- Theorem 1.1 in full: existence and persistence for the same `(Λ, Z)`. -/
theorem readingAR_thm_1_1_full :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kF Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module Λ Z) (_ : Module kF Z) (_ : IsScalarTower kF Λ Z),
      ARData kF Λ Z ∧ ARPersists kF Λ Z := sorry

/-- `M` is a generator in the sense that `Λ ∈ add M`: `Λ` is a direct summand of `M`. -/
def IsGeneratorModule (Λ : Type) [Ring Λ] (M : Type) [AddCommGroup M] [Module Λ M] : Prop :=
  ∃ (i : Λ →ₗ[Λ] M) (p : M →ₗ[Λ] Λ), p.comp i = LinearMap.id

/-- The generator formulation fails: `Z ⊕ Λ` is a finite-dimensional nonprojective generator
with `Ext^i(Z ⊕ Λ, Z ⊕ Λ) = 0` for `i ≥ 1`. -/
theorem readingAR_generator :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra kF Λ) (Z : Type) (_ : AddCommGroup Z)
      (_ : Module Λ Z) (_ : Module kF Z) (_ : IsScalarTower kF Λ Z),
      ARData kF Λ Z ∧
      Module.Finite kF (Z × Λ) ∧ ¬ Module.Projective Λ (Z × Λ) ∧ IsGeneratorModule Λ (Z × Λ) ∧
      ExtVanishing (ModuleCat.of Λ (Z × Λ)) (ModuleCat.of Λ (Z × Λ)) := sorry

/-! ## The conjectures -/

/-- The Auslander–Reiten conjecture over the commutative Artinian ring `S`: every finitely
generated module `M` over an Artin `S`-algebra `R` with `Ext^i(M, M ⊕ R) = 0` for all `i > 0`
is projective. -/
def ARConjectureOver (S : Type) [CommRing S] [IsArtinianRing S] : Prop :=
  ∀ (R : Type) [Ring R] [Algebra S R] [Module.Finite S R] (M : ModuleCat.{0} R),
    Module.Finite R M → ExtVanishing M (M ⊞ ModuleCat.of R R) → Module.Projective R M

/-- The Auslander–Reiten conjecture for all Artin algebras. -/
def ARConjecture : Prop :=
  ∀ (S : Type) [CommRing S] [IsArtinianRing S], ARConjectureOver S

/-- The Gorenstein-projective conjecture over `S`: a finite Gorenstein-projective module `M`
over an Artin `S`-algebra with `Ext^i(M, M) = 0` for `i > 0` is projective. -/
def GPConjectureOver (S : Type) [CommRing S] [IsArtinianRing S] : Prop :=
  ∀ (R : Type) [Ring R] [Algebra S R] [Module.Finite S R] (M : ModuleCat.{0} R),
    Module.Finite R M → IsGorensteinProjective R M → ExtVanishing M M → Module.Projective R M

/-- The Gorenstein-projective conjecture for all Artin algebras. -/
def GPConjecture : Prop :=
  ∀ (S : Type) [CommRing S] [IsArtinianRing S], GPConjectureOver S

/-- "Both conjectures fail for Artin algebras." -/
theorem readingAR_conjectures_fail : ¬ ARConjecture ∧ ¬ GPConjecture := sorry

/-- ... "including finite-dimensional algebras over an algebraically closed field of
characteristic two" (take `K` an algebraic closure of `kF`). -/
theorem readingAR_conjectures_fail_algClosed :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K 2),
      ¬ ARConjectureOver K ∧ ¬ GPConjectureOver K := sorry

/-! ## The Tachikawa paper -/

/-- `A ≃ DA` as `A`-bimodules, `D = Hom_k(-, k)`, with `(a • f • b)(y) = f(b y a)`. -/
def IsSymmetricAlgebra (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] : Prop :=
  ∃ e : A ≃ₗ[k] (A →ₗ[k] k), ∀ a x b y : A, e (a * x * b) y = e x (b * y * a)

/-- The conclusions of Theorem 1.1 of the Tachikawa paper. -/
structure TachData (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
    (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] : Prop where
  findimAlg : Module.Finite k A
  symmetric : IsSymmetricAlgebra k A
  findimMod : Module.Finite k M
  nonprojective : ¬ Module.Projective A M
  extSelf : ExtVanishing (ModuleCat.of A M) (ModuleCat.of A M)

/-- Persistence of the Theorem 1.1 conclusions after every field extension. -/
def TachPersists (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
    (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], TachData K (K ⊗[k] A) (K ⊗[k] M)

/-- Tachikawa, Theorem 1.1. -/
theorem readingTach_thm_1_1 :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra kF A) (M : Type) (_ : AddCommGroup M)
      (_ : Module A M) (_ : Module kF M) (_ : IsScalarTower kF A M), TachData kF A M := sorry

/-- The sentence after Theorem 1.1: the same module has `Ext^i(M, M ⊕ A) = 0` for `i > 0`. -/
theorem readingTach_ext_with_A :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra kF A) (M : Type) (_ : AddCommGroup M)
      (_ : Module A M) (_ : Module kF M) (_ : IsScalarTower kF A M),
      TachData kF A M ∧ ExtVanishing (ModuleCat.of A M) (ModuleCat.of A M ⊞ ModuleCat.of A A) :=
  sorry

/-- The abstract's last sentence for Theorem 1.1: persistence after every extension of `k`. -/
theorem readingTach_persistence :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra kF A) (M : Type) (_ : AddCommGroup M)
      (_ : Module A M) (_ : Module kF M) (_ : IsScalarTower kF A M),
      TachData kF A M ∧ TachPersists kF A M := sorry

/-- Tachikawa's second conjecture: every finite-dimensional self-orthogonal module over a
finite-dimensional self-injective algebra is projective.  (Self-injective: `A` is injective as a
left module over itself; for finite-dimensional algebras this is equivalent to the right-handed
version.  Finite-dimensional modules are taken as finitely generated `A`-modules.) -/
def TachikawaSecondConjecture : Prop :=
  ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] [Module.Finite k A],
    Injective (ModuleCat.of A A) →
    ∀ (M : ModuleCat.{0} A), Module.Finite A M → ExtVanishing M M → Module.Projective A M

/-- "In particular, Tachikawa's second conjecture is false." -/
theorem readingTach_conjecture_false : ¬ TachikawaSecondConjecture := sorry

/-- A symmetric counterexample to the Auslander–Reiten conjecture. -/
theorem readingTach_AR_false : ¬ ARConjecture := sorry

/-
Ambiguities and choices.

* Field: `kF` is `FractionRing (MvPolynomial (Fin 3) (ZMod 2))`; `q, H₁, H₂` are the three
  variables, algebraically independent by construction.  Any field generated by three
  algebraically independent elements over `𝔽₂` is isomorphic to it.
* Algebras and modules live in `Type` (universe 0); an existential over them gives a
  structure-carrying type via explicit instance binders.  `Module.Finite k Λ` is
  "finite-dimensional"; modules carry a compatible `k`-structure (`IsScalarTower k Λ Z`) and are
  finite-dimensional over `k` (in `ARConjectureOver`/`Tachikawa` conjecture I use finite generation
  over the ring, equivalent for finite algebras).
* Ext: Mathlib's `Abelian.Ext` in the abelian category `ModuleCat Λ` (which has `HasExt`);
  "= 0" is "every element of the group is `0`" (`ExtVanishing`), for `i ≥ 1` as naturals.
  `Ext(Z, Λ)` uses `ModuleCat.of Λ Λ`; `M ⊕ R` is the biproduct `M ⊞ R`.
* Projective: `Module.Projective Λ Z` (equivalently projective in `ModuleCat`).
* Gorenstein-projective: exactly as the text says; a complex `P : ℤ → Type` with maps
  `d n : P n → P (n+1)`; exact at each spot; `Hom(-,Λ)`-exactness written as: a map `φ` out of
  `P (n+1)` killing the image of `d n` factors through `d (n+1)` (the other inclusion follows from
  `d ∘ d = 0`); "a cokernel" means iso to `P (n+1)/im d n` for some `n` (any spot, by shift).
  The ambient algebra is not assumed Gorenstein.
* Radical: Jacobson radical `TwoSidedIdeal.jacobson ⊥`; `Λ/rad Λ ≃ k⁸` as `k`-algebras
  (`Fin 8 → k`), `rad(Λ)^4 ≠ 0` as: a nonzero product of four radical elements (the ideal power is
  spanned by them).
* Persistence: `K` ranges over fields in `Type` with `Algebra k K` (a field extension up to
  the structure map, injective automatically); algebra `K ⊗[k] Λ`, module `K ⊗[k] Z` with the
  action `(c ⊗ a)(c' ⊗ z) = cc' ⊗ az` (`actHom`, from `Module.End.baseChangeHom`); the conclusions
  are `ARData K …`, including nonprojective, Ext-vanishing, Gorenstein-projective, split with
  `K⁸`, and `rad⁴ ≠ 0`.  Three theorems: base only, persistence only (without the base statement),
  both together.
* Generator: `Λ ∈ add (Z ⊕ Λ)`, i.e. `Λ` is a retract; the direct sum is modelled as `Z × Λ`
  (isomorphic to the biproduct).  The sentence's "Ext is additive" is not restated.
* "Both conjectures fail for Artin algebras": `¬ ARConjecture ∧ ¬ GPConjecture` over all
  commutative Artinian `S` (Artin algebra: `Algebra S R`, `Module.Finite S R`); the algebraically
  closed characteristic-two statement is `readingAR_conjectures_fail_algClosed`, over a field
  `K` as the Artinian base ring (finite-dimensional algebras over `K`).
* Tachikawa's theorem has no Ext(M, Λ) clause; `readingTach_ext_with_A` states the "sentence after".
  Persistence for Tachikawa's `Ext(M, M ⊕ A)` is not separately stated; the abstract's last
  sentence is taken for Theorem 1.1's conclusions (`TachData`).  The associated endomorphism
  algebra and the Nakayama-type conjectures are not formalised.
* Symmetric: `e : A ≃ₗ[k] Hom_k(A, k)` with `e (a x b) = (y ↦ e x (b y a))`; a bimodule iso for
  the standard bimodule structure on `DA`.
* Self-injective in `TachikawaSecondConjecture`: left self-injective (`Injective (of A A)`); that
  symmetric implies self-injective is not stated here.
* Junk values: none; no division, no subtraction, no `sSup`; cardinalities not used.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T1228Z/O/ar/C/reading.lean

/-!
Blind reading C of target O, family `ar`: O106, the Auslander–Reiten conjecture
(paper `auslander.tex`) and Tachikawa's second conjecture (paper `tachikawa.tex`).

Representation choices are listed in the comment block at the end of this file.
-/

namespace ReaderC

open CategoryTheory

/-- The field `k = F_2(q, H_1, H_2)`: the fraction field of the polynomial ring in three
indeterminates over `ZMod 2`. The indeterminates `X 0, X 1, X 2` play the roles of `q, H_1, H_2`
and are algebraically independent. -/
abbrev Kfield : Type := FractionRing (MvPolynomial (Fin 3) (ZMod 2))

/-- `Ext^i_Λ(M, N) = 0`, written as `Subsingleton` of Mathlib's `Ext` in `ModuleCat`. -/
def ExtZero (Λ : Type) [Ring Λ] (M N : Type) [AddCommGroup M] [Module Λ M]
    [AddCommGroup N] [Module Λ N] (i : ℕ) : Prop :=
  Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ N) i)

/-- Gorenstein-projective, as the text defines it: a cokernel (here: a quotient of `P 0` with
kernel `range (d 1)`) inside a doubly infinite exact complex `d` of finite projective
modules `P i`, which stays exact after applying `Hom_Λ(-, Λ)`. -/
def IsGorensteinProjective (Λ : Type) [Ring Λ] (M : Type) [AddCommGroup M] [Module Λ M] : Prop :=
  ∃ (P : ℤ → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module Λ (P i))
    (d : ∀ i : ℤ, P i →ₗ[Λ] P (i - 1)),
    (∀ i, Module.Finite Λ (P i) ∧ Module.Projective Λ (P i)) ∧
    -- exactness of the complex: ker d_i = im d_{i+1}
    (∀ i : ℤ, ∀ x : P i, d i x = 0 ↔ ∃ y : P (i + 1), HEq (d (i + 1) y) x) ∧
    -- exactness of Hom(P, Λ) at every Hom(P_i, Λ)
    (∀ i : ℤ, ∀ g : P i →ₗ[Λ] Λ,
      (∀ y : P (i + 1), ∀ z : P i, HEq z (d (i + 1) y) → g z = 0) ↔
        ∃ h : P (i - 1) →ₗ[Λ] Λ, ∀ x : P i, g x = h (d i x)) ∧
    -- M is a cokernel of d_1 : P_1 → P_0
    ∃ f : P (1 - 1) →ₗ[Λ] M, Function.Surjective f ∧ LinearMap.ker f = LinearMap.range (d 1)

/-- The Jacobson radical of a ring, via the unit characterization:
`x ∈ rad Λ` iff `1 - x y` is a unit for every `y`. -/
def JacRad (Λ : Type) [Ring Λ] : Set Λ :=
  {x | ∀ y : Λ, IsUnit (1 - x * y)}

/-- `rad(Λ)^4 ≠ 0`: the fourth power of the radical, i.e. the additive span of all
products of four radical elements, is not zero. -/
def RadPowFourNonzero (Λ : Type) [Ring Λ] : Prop :=
  AddSubgroup.closure {p : Λ | ∃ a b c d : Λ, a ∈ JacRad Λ ∧ b ∈ JacRad Λ ∧
    c ∈ JacRad Λ ∧ d ∈ JacRad Λ ∧ p = a * b * c * d} ≠ ⊥

/-- `Λ / rad Λ ≃ K^8`, with the quotient by the two-sided ideal with carrier `rad Λ`. -/
def RadQuotientIsKEight (K : Type) [Field K] (Λ : Type) [Ring Λ] : Prop :=
  ∃ I : TwoSidedIdeal Λ, (I : Set Λ) = JacRad Λ ∧ Nonempty (RingCon.Quotient I.ringCon ≃+* (Fin 8 → K))

/-- The conclusions of Theorem 1.1 of the Auslander–Reiten paper for a pair `(Λ, Z)`,
with `K` the base field used for the semisimple quotient. -/
def Conclusions (K : Type) [Field K] (Λ : Type) [Ring Λ] [Algebra K Λ]
    (Z : Type) [AddCommGroup Z] [Module Λ Z] : Prop :=
  ¬ Module.Projective Λ Z ∧
  (∀ i : ℕ, 1 ≤ i → ExtZero Λ Z Z i ∧ ExtZero Λ Z Λ i) ∧
  IsGorensteinProjective Λ Z ∧
  RadQuotientIsKEight K Λ ∧
  RadPowFourNonzero Λ

/-- The base change `K ⊗_k Z` as a `K ⊗_k Λ`-module: a module structure whose action is
`(c ⊗ l) • (d ⊗ z) = (c d) ⊗ (l z)`, together with the conclusions for `K ⊗_k Λ` and `K ⊗_k Z`.
Mathlib gives no ready-made instance for this, so the structure is stated as an existential
over the instance, pinned down by its action on pure tensors. -/
def BaseChangeConclusions (k K : Type) [Field k] [Field K] [Algebra k K] (Λ : Type) [Ring Λ]
    [Algebra k Λ] (Z : Type) [AddCommGroup Z] [Module Λ Z] [Module k Z] : Prop :=
  ∃ (_ : Module (TensorProduct k K Λ) (TensorProduct k K Z)),
    (∀ (c d : K) (l : Λ) (z : Z),
      ((c ⊗ₜ[k] l : TensorProduct k K Λ) • (d ⊗ₜ[k] z : TensorProduct k K Z)) =
        ((c * d) ⊗ₜ[k] (l • z) : TensorProduct k K Z)) ∧
    Conclusions K (TensorProduct k K Λ) (TensorProduct k K Z)

/-- The Auslander–Reiten conjecture for finite-dimensional algebras over a field `K`:
a finite-dimensional module `M` with `Ext^i(M, M ⊕ A) = 0` for all `i > 0` is projective. -/
def ARConj (K : Type) [Field K] : Prop :=
  ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [FiniteDimensional K M],
    (∀ i : ℕ, 1 ≤ i → ExtZero A M (M × A) i) → Module.Projective A M

/-- The Auslander–Reiten conjecture over all fields. -/
def ARConjecture : Prop :=
  ∀ (K : Type) [Field K], ARConj K

/-- The Gorenstein-projective conjecture for finite-dimensional algebras over `K`: a finite
Gorenstein-projective module with `Ext^i(M, M) = 0` for `i > 0` is projective. -/
def GorConj (K : Type) [Field K] : Prop :=
  ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [FiniteDimensional K M],
    IsGorensteinProjective A M → (∀ i : ℕ, 1 ≤ i → ExtZero A M M i) → Module.Projective A M

/-- The Gorenstein-projective conjecture over all fields. -/
def GorConjecture : Prop :=
  ∀ (K : Type) [Field K], GorConj K

/-! ### Theorem 1.1 of the Auslander–Reiten paper, one sentence at a time -/

/-- Sentence 1 of Theorem 1.1 (the module part): there is a finite-dimensional algebra over
`k` and a finite-dimensional nonprojective module `Z` with `Ext^i(Z, Z) = Ext^i(Z, Λ) = 0`
for all `i ≥ 1`, and `Z` is Gorenstein-projective. -/
theorem reading_ar_thm11_module :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra Kfield Λ) (_ : FiniteDimensional Kfield Λ)
      (Z : Type) (_ : AddCommGroup Z) (_ : Module Λ Z) (_ : Module Kfield Z)
      (_ : IsScalarTower Kfield Λ Z) (_ : FiniteDimensional Kfield Z),
      ¬ Module.Projective Λ Z ∧
      (∀ i : ℕ, 1 ≤ i → ExtZero Λ Z Z i ∧ ExtZero Λ Z Λ i) ∧
      IsGorensteinProjective Λ Z := sorry

/-- Sentence 2 of Theorem 1.1 (the split semisimple quotient): `Λ / rad Λ ≃ k^8` and
`rad(Λ)^4 ≠ 0`, for the same kind of algebra. -/
theorem reading_ar_thm11_radical :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra Kfield Λ) (_ : FiniteDimensional Kfield Λ),
      RadQuotientIsKEight Kfield Λ ∧ RadPowFourNonzero Λ := sorry

/-- Sentence 3 of Theorem 1.1 (persistence, on its own): the conclusions survive every field
extension `K` of `k`, for the base changes `K ⊗_k Λ` and `K ⊗_k Z`. -/
theorem reading_ar_thm11_persistence :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra Kfield Λ) (_ : FiniteDimensional Kfield Λ)
      (Z : Type) (_ : AddCommGroup Z) (_ : Module Λ Z) (_ : Module Kfield Z)
      (_ : IsScalarTower Kfield Λ Z) (_ : FiniteDimensional Kfield Z),
      ∀ (K : Type) [Field K] [Algebra Kfield K], BaseChangeConclusions Kfield K Λ Z := sorry

/-- Theorem 1.1 together: the module, radical and persistence sentences hold for one
pair `(Λ, Z)`. -/
theorem reading_ar_thm11_together :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra Kfield Λ) (_ : FiniteDimensional Kfield Λ)
      (Z : Type) (_ : AddCommGroup Z) (_ : Module Λ Z) (_ : Module Kfield Z)
      (_ : IsScalarTower Kfield Λ Z) (_ : FiniteDimensional Kfield Z),
      Conclusions Kfield Λ Z ∧
      ∀ (K : Type) [Field K] [Algebra Kfield K], BaseChangeConclusions Kfield K Λ Z := sorry

/-- The generator formulation sentence: `Z ⊕ Λ` is a nonprojective generator (every module
is a quotient of a direct sum of copies of `Z ⊕ Λ`) with no positive self-extensions. -/
theorem reading_ar_generator_formulation :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra Kfield Λ) (_ : FiniteDimensional Kfield Λ)
      (Z : Type) (_ : AddCommGroup Z) (_ : Module Λ Z) (_ : Module Kfield Z)
      (_ : IsScalarTower Kfield Λ Z) (_ : FiniteDimensional Kfield Z),
      ¬ Module.Projective Λ (Z × Λ) ∧
      (∀ M : Type, [AddCommGroup M] → [Module Λ M] →
        ∃ (ι : Type) (f : (ι → Z × Λ) →ₗ[Λ] M), Function.Surjective f) ∧
      (∀ i : ℕ, 1 ≤ i → ExtZero Λ (Z × Λ) (Z × Λ) i) := sorry

/-- The sentence "all positive Ext groups with first argument `Λ` vanish" (Λ projective over
itself), for the algebra of Theorem 1.1. -/
theorem reading_ar_ext_first_argument_lambda :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra Kfield Λ) (_ : FiniteDimensional Kfield Λ),
      ∀ (N : Type) [AddCommGroup N] [Module Λ N] (i : ℕ), 1 ≤ i → ExtZero Λ Λ N i := sorry

/-- The conjectures fail for Artin algebras, including finite-dimensional algebras over an
algebraically closed field of characteristic two: there is such a field `K` over which both
the Auslander–Reiten conjecture and the Gorenstein-projective conjecture are refuted. -/
theorem reading_ar_conjectures_fail_alg_closed_char_two :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K 2 ∧ ¬ ARConj K ∧ ¬ GorConj K := sorry

/-- Global form of the refutations: both conjectures are false. -/
theorem reading_ar_conjectures_false :
    ¬ ARConjecture ∧ ¬ GorConjecture := sorry

/-! ### Tachikawa's second conjecture, paper `tachikawa.tex` -/

/-- `A` is symmetric: `A ≃ DA` as `A`-bimodules, with `D = Hom_K(-, K)` and bimodule action
`(a · f · b)(y) = f(b y a)`. The isomorphism `φ` satisfies `φ(a x b) = a · φ(x) · b`. -/
def IsSymmetric (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] : Prop :=
  ∃ φ : A ≃ₗ[K] Module.Dual K A, ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)

/-- Tachikawa's second conjecture: every finite-dimensional self-orthogonal module over a
finite-dimensional self-injective algebra is projective. -/
def TachikawaSecondConj : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
    Module.Injective A A →
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
      [FiniteDimensional K M],
      (∀ i : ℕ, 1 ≤ i → ExtZero A M M i) → Module.Projective A M

/-- Theorem 1.1 of the Tachikawa paper: a finite-dimensional symmetric algebra `A` over
`k = F_2(q, H_1, H_2)` and a finite-dimensional nonprojective module `M` with
`Ext^i(M, M) = 0` for all `i > 0`. -/
theorem reading_tach_thm11 :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra Kfield A) (_ : FiniteDimensional Kfield A)
      (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module Kfield M)
      (_ : IsScalarTower Kfield A M) (_ : FiniteDimensional Kfield M),
      IsSymmetric Kfield A ∧ ¬ Module.Projective A M ∧
      (∀ i : ℕ, 1 ≤ i → ExtZero A M M i) := sorry

/-- The sentence after Theorem 1.1: since `A` is self-injective, `Ext^i(M, M ⊕ A) = 0` for
`i > 0`. Stated as: for every finite-dimensional self-injective algebra and every module with
self-vanishing Ext, the Ext groups into `M ⊕ A` vanish. -/
theorem reading_tach_sentence_after_thm11 :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
      Module.Injective A A →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
        [FiniteDimensional K M],
        (∀ i : ℕ, 1 ≤ i → ExtZero A M M i) → ∀ i : ℕ, 1 ≤ i → ExtZero A M (M × A) i := sorry

/-- The Tachikawa counterexample as a refutation: Tachikawa's second conjecture is false. -/
theorem reading_tach_conjecture_false : ¬ TachikawaSecondConj := sorry

/-- Abstract's last sentence, as far as it applies to Theorem 1.1 of the Tachikawa paper:
the nonprojectivity and the vanishing of self-extensions persist after every field extension
`K` of `k`, for `K ⊗_k A` and `K ⊗_k M`. -/
theorem reading_tach_persistence :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra Kfield A) (_ : FiniteDimensional Kfield A)
      (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module Kfield M)
      (_ : IsScalarTower Kfield A M) (_ : FiniteDimensional Kfield M),
      IsSymmetric Kfield A ∧
      ∀ (K : Type) [Field K] [Algebra Kfield K],
        ∃ (_ : Module (TensorProduct Kfield K A) (TensorProduct Kfield K M)),
          (∀ (c d : K) (a : A) (m : M),
            ((c ⊗ₜ[Kfield] a : TensorProduct Kfield K A) • (d ⊗ₜ[Kfield] m :
              TensorProduct Kfield K M)) = ((c * d) ⊗ₜ[Kfield] (a • m) :
              TensorProduct Kfield K M)) ∧
          ¬ Module.Projective (TensorProduct Kfield K A) (TensorProduct Kfield K M) ∧
          (∀ i : ℕ, 1 ≤ i →
            ExtZero (TensorProduct Kfield K A) (TensorProduct Kfield K M)
              (TensorProduct Kfield K M) i) := sorry

/-! ### Comment block: ambiguities and choices

* Field: `k = F_2(q, H_1, H_2)` is `FractionRing (MvPolynomial (Fin 3) (ZMod 2))` with
  `q, H_1, H_2` the three variables. The fraction field of a polynomial ring in three
  indeterminates is the rational function field, so algebraic independence holds by
  construction. The Tachikawa and Auslander–Reiten papers use the same field.
* Finite-dimensional algebras and modules: `Λ` is a `Ring` with `Algebra k Λ` and
  `FiniteDimensional k Λ`. A finite-dimensional left module `Z` carries `Module k Z`,
  `IsScalarTower k Λ Z` and `FiniteDimensional k Z`. The `Module k` instance is
  the k-structure compatible with the algebra.
* Ext: Mathlib's `CategoryTheory.Abelian.Ext` on `ModuleCat` (through `ModuleCat.of`).
  "`Ext^i = 0`" is written as `Subsingleton`, because Ext is a group and a group is zero
  exactly when it is a subsingleton. This needs a `HasExt` instance for `ModuleCat`; if
  Mathlib does not supply it, the file will not compile and this is the point to revisit.
* Projective and finite projective: `Module.Projective Λ P` and `Module.Finite Λ P`
  (finitely generated projective).
* Gorenstein-projective: as the text defines it. The complex is indexed by `ℤ` with
  `d i : P i → P (i - 1)`. Exactness is written with `HEq`, because `d (i+1) y` lives in
  `P (i + 1 - 1)`, which is not definitionally `P i`. "Exact after Hom(-, Λ)" is written at
  every `Hom(P i, Λ)` with the image condition `h ∘ d i` and the kernel condition
  `g ∘ d (i+1) = 0`, again with `HEq`. The cokernel condition uses `P (1 - 1)`
  for `P 0`, to avoid defeq issues. The module `M` is the cokernel of `d 1`: a surjection
  `P(0) → M` with kernel `range (d 1)`.
* The Gorenstein-projective definition in the text quantifies over all finite projective
  complexes; `IsGorensteinProjective` takes the ring `Λ` as its base and does not use `k`.
* Radical: the Jacobson radical is `JacRad Λ = {x | ∀ y, IsUnit (1 - x y)}`. This is the
  standard unit characterization, valid for noncommutative rings. Mathlib's
  `Ideal.jacobson` and `Submodule.jacobson` do not apply to a two-sided ideal of a
  noncommutative ring directly.
* `Λ / rad Λ ≃ k^8`: the quotient is taken by a `TwoSidedIdeal` whose carrier equals
  `JacRad Λ`. The iso is a ring isomorphism to `Fin 8 → k`. The text says "split" and
  "≃ k^8", which in a k-algebra sense would need the k-algebra structure on `Λ ⧸ I`;
  that structure is not constructed here, so the statement is only a ring iso. This is
  the one place where the reading is weaker than the text.
* `rad(Λ)^4 ≠ 0`: the fourth power of the radical is the additive closure of products of
  four radical elements. This is the usual product of ideals, because the radical is a
  two-sided ideal.
* Persistence: "every field extension of k" is quantified as `∀ K [Field K] [Algebra k K]`.
  The base changes are `TensorProduct k K Λ` and `TensorProduct k K Z`, with the algebra
  and module structures from Mathlib's tensor-product instances. The semisimple quotient
  `K^8` is taken over the extension field `K`. If the instance search for the tensor
  modules fails, the file will not compile, and that is the point to revisit.
* Algebraic closure: "one can extend scalars to an algebraic closure of k" is stated as
  "there is an algebraically closed field `K` of characteristic two, over which both
  conjectures are refuted" (`reading_ar_conjectures_fail_alg_closed_char_two`). The text
  does not say that the field is an extension of k in that statement, so `K` is arbitrary.
  The conjectures are stated over an arbitrary field `K`, which is the finite-dimensional
  special case of Artin algebras. Commutative Artinian bases are not modelled.
* The Auslander–Reiten conjecture: `Ext^i(M, M ⊕ A) = 0` is written with `M × A` as the
  direct sum. Finite generation of `M` is taken as `FiniteDimensional K M`.
* The generator formulation: "generator" means every module is a quotient of a direct sum
  (indexed by any type `ι`) of copies of `Z × Λ`, written with the surjection
  `(ι → Z × Λ) →ₗ M`.
* Tachikawa's conjecture: quantified over all fields `K`, all finite-dimensional
  self-injective algebras `A` over `K` (given by `Module.Injective A A`), and all
  finite-dimensional self-orthogonal modules. The symmetric condition `A ≃ DA` is written
  with `φ : A ≃ₗ[K] Module.Dual K A` and the bimodule condition
  `φ(a x b) y = φ x (b y a)`, where `D A = Module.Dual K A` carries the bimodule action
  `(a · f · b)(y) = f(b y a)`.
* The sentence "Ext(M, M ⊕ A) = 0" after Tachikawa's Theorem 1.1 is written as the
  implication from a self-injective algebra and self-orthogonal `M`.
* The abstract's last sentence is stated for Theorem 1.1 only: nonprojectivity and the
  self-extension vanishing persist under `K ⊗_k -`. The symmetric property is not claimed
  to persist.
* Missing from the excerpts: the Auslander–Reiten paper's remaining body (only the
  abstract and the introduction are given), so no further sentences are read.
-/

end ReaderC
