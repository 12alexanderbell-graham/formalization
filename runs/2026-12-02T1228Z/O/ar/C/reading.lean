import Mathlib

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
