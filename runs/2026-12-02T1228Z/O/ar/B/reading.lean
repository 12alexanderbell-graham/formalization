import Mathlib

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
