import Mathlib

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj

universe u

namespace ReaderShaAVA

/-! ## Abelian varieties -/

/-- An abelian variety over a field `k`: a `k`-scheme `X → Spec k` (an object of `Over (Spec k)`)
which is a group object in `k`-schemes (`GrpObj` for the cartesian monoidal structure of
`Over (Spec k)`, i.e. fibre products over `Spec k`), is a variety (geometrically integral,
separated, of finite type) and is complete (proper over `k`). -/
structure AbelianVariety (k : Type u) [Field k] where
  /-- The underlying `k`-scheme. -/
  X : Over (Spec (CommRingCat.of k))
  /-- Group law `m`, inverse `inv` and unit `e`, satisfying the group axioms in `k`-schemes. -/
  [grp : GrpObj X]
  [geomIntegral : GeometricallyIntegral X.hom]
  [separated : IsSeparated X.hom]
  [locFiniteType : LocallyOfFiniteType X.hom]
  [quasiCompact : QuasiCompact X.hom]
  [proper : IsProper X.hom]

attribute [instance] AbelianVariety.grp

variable {k : Type u} [Field k]

/-! ## Points -/

/-- `Spec R` as a `k`-scheme, for a `k`-algebra `R`. -/
noncomputable def specOver (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- A `k`-algebra map `R → S` gives a `k`-morphism `Spec S → Spec R`. -/
noncomputable def specOverMap {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) : specOver k S ⟶ specOver k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    simp only [specOver, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp)

lemma specOverMap_comp {R S T : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] [CommRing T] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specOverMap (ψ.comp φ) = specOverMap ψ ≫ specOverMap φ := by
  ext1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The `R`-points `A(R)`: morphisms of `k`-schemes `Spec R → A`. The group structure is the one
induced by the group object structure (`CategoryTheory.Hom.group`). -/
abbrev Points (A : AbelianVariety k) (R : Type u) [CommRing R] [Algebra k R] : Type u :=
  specOver k R ⟶ A.X

/-- The group homomorphism `A(R) → A(S)` induced by a `k`-algebra map `R → S`. -/
noncomputable def Points.map (A : AbelianVariety k) {R S : Type u} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) : Points A R →* Points A S where
  toFun P := specOverMap φ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' _ _ := MonObj.comp_mul _ _ _

lemma Points.map_comp (A : AbelianVariety k) {R S T : Type u} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T)
    (P : Points A R) : Points.map A (ψ.comp φ) P = Points.map A ψ (Points.map A φ P) := by
  simp [Points.map, specOverMap_comp]

/-! ## Galois action -/

/-- An element of `Field.absoluteGaloisGroup F` as an `F`-automorphism of `F̄`. -/
def toAut {F : Type u} [Field F] (σ : Field.absoluteGaloisGroup F) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := σ

variable (k) in
/-- An element of `Gal(F̄/F)` (where `F̄ = AlgebraicClosure F`), viewed as a `k`-algebra map. -/
noncomputable def galAlgHom {F : Type u} [Field F] [Algebra k F]
    (σ : Field.absoluteGaloisGroup F) : AlgebraicClosure F →ₐ[k] AlgebraicClosure F :=
  ((toAut σ).restrictScalars k).toAlgHom

lemma galAlgHom_mul {F : Type u} [Field F] [Algebra k F] (σ τ : Field.absoluteGaloisGroup F) :
    galAlgHom k (σ * τ) = (galAlgHom k σ).comp (galAlgHom k τ) := by
  ext x; rfl

/-- The Galois action of `Gal(F̄/F)` on `A(F̄)`: `σ • P = A(σ)(P)`, i.e. `P ∘ Spec(σ)`. -/
noncomputable def act (A : AbelianVariety k) {F : Type u} [Field F] [Algebra k F]
    (σ : Field.absoluteGaloisGroup F) :
    Points A (AlgebraicClosure F) →* Points A (AlgebraicClosure F) :=
  Points.map A (galAlgHom k σ)

lemma act_mul (A : AbelianVariety k) {F : Type u} [Field F] [Algebra k F]
    (σ τ : Field.absoluteGaloisGroup F) (P : Points A (AlgebraicClosure F)) :
    act A (σ * τ) P = act A σ (act A τ P) := by
  simp only [act, galAlgHom_mul, Points.map_comp]

/-! ## Continuous 1-cocycles and `H¹` -/

variable (F : Type u) [Field F] [Algebra k F]

/-- Continuous 1-cocycles `Gal(F̄/F) → A(F̄)` (Krull topology on the Galois group, discrete
topology on the points: continuity = local constancy). Written multiplicatively and without
assuming commutativity (left action, `f(στ) = f(σ) · σ(f(τ))`). -/
structure Cocycle (A : AbelianVariety k) where
  toFun : Field.absoluteGaloisGroup F → Points A (AlgebraicClosure F)
  cont : IsLocallyConstant toFun
  cocycle : ∀ σ τ, toFun (σ * τ) = toFun σ * act A σ (toFun τ)

variable {F}

/-- Two cocycles are cohomologous if they differ by a coboundary:
`g(σ) = b⁻¹ · f(σ) · σ(b)`. For commutative `A(F̄)` this is `g = f · (σ ↦ σ(b)/b)`. -/
def Cohomologous {A : AbelianVariety k} (f g : Cocycle F A) : Prop :=
  ∃ b : Points A (AlgebraicClosure F), ∀ σ, g.toFun σ = b⁻¹ * f.toFun σ * act A σ b

variable (F) in
instance cohomologousSetoid (A : AbelianVariety k) : Setoid (Cocycle F A) where
  r := Cohomologous
  iseqv :=
    { refl := fun f => ⟨1, fun σ => by simp⟩
      symm := fun {f g} ⟨b, h⟩ => ⟨b⁻¹, fun σ => by simp [h, mul_assoc]⟩
      trans := fun {f g h} ⟨b, hb⟩ ⟨c, hc⟩ => ⟨b * c, fun σ => by
        simp [hb, hc, mul_assoc]⟩ }

variable (F) in
/-- `H¹(F, A) = H¹(Gal(F̄/F), A(F̄))`: continuous cocycles modulo coboundaries. -/
def H1 (A : AbelianVariety k) : Type u := Quotient (cohomologousSetoid F A)

variable (F) in
/-- The trivial cocycle `σ ↦ 1`. -/
noncomputable def Cocycle.one (A : AbelianVariety k) : Cocycle F A where
  toFun _ := 1
  cont := IsLocallyConstant.const 1
  cocycle σ τ := by simp

variable (F) in
/-- The neutral class of `H¹(F, A)`. -/
noncomputable def H1.zero (A : AbelianVariety k) : H1 F A := Quotient.mk _ (Cocycle.one F A)

/-! ## Restriction to a local field -/

/-- The map `Gal(F̄/F) → Gal(k̄/k)` attached to an embedding `j : k̄ → F̄` over `k`
(Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra` for the algebra structure given by `j`). -/
noncomputable def galRes (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) :
    Field.absoluteGaloisGroup F →ₜ* Field.absoluteGaloisGroup k :=
  letI : Algebra (AlgebraicClosure k) (AlgebraicClosure F) := j.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  Field.absoluteGaloisGroup.mapOfAlgebra k F

lemma galRes_spec (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F)
    (σ : Field.absoluteGaloisGroup F) (x : AlgebraicClosure k) :
    j (toAut (galRes j σ) x) = toAut σ (j x) := by
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure F) := j.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  exact AlgEquiv.restrictNormal_commutes
    ((toAut σ).restrictScalars k) (AlgebraicClosure k) x

lemma galRes_equivariant (A : AbelianVariety k) (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F)
    (σ : Field.absoluteGaloisGroup F) (P : Points A (AlgebraicClosure k)) :
    Points.map A j (act A (galRes j σ) P) = act A σ (Points.map A j P) := by
  have h : j.comp (galAlgHom k (galRes j σ)) = (galAlgHom k σ).comp j :=
    AlgHom.ext fun x => galRes_spec j σ x
  simp only [act, ← Points.map_comp, h]

/-- Restriction of cocycles along `Gal(F̄/F) → Gal(k̄/k)`, composed with `A(k̄) → A(F̄)`. -/
noncomputable def Cocycle.res {A : AbelianVariety k}
    (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) (f : Cocycle k A) : Cocycle F A where
  toFun σ := Points.map A j (f.toFun (galRes j σ))
  cont := (f.cont.comp_continuous (galRes j).continuous).comp _
  cocycle σ τ := by
    simp only [map_mul, f.cocycle, galRes_equivariant]

/-- The restriction map `H¹(k, A) → H¹(F, A)` determined by the embedding `j : k̄ → F̄`. -/
noncomputable def H1.res {A : AbelianVariety k}
    (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) : H1 k A → H1 F A :=
  Quotient.map (Cocycle.res j) (fun f g ⟨b, hb⟩ => ⟨Points.map A j b, fun σ => by
    simp [Cocycle.res, hb, galRes_equivariant]⟩)

/-! ## Tate–Shafarevich group -/

open NumberField IsDedekindDomain

/-- `Ш(A/k)`: the classes in `H¹(k, A)` whose restriction to `H¹(k_v, A)` is trivial for every
place `v` (every infinite place, with `k_v = v.Completion`, and every finite place, i.e. every
height-one prime of `𝓞 k`, with `k_v = v.adicCompletion k`), the restrictions being taken along
the given embeddings `k̄ → k̄_v` over `k`. -/
def Sha [NumberField k] (A : AbelianVariety k)
    (jinf : ∀ v : InfinitePlace k, AlgebraicClosure k →ₐ[k] AlgebraicClosure v.Completion)
    (jfin : ∀ v : HeightOneSpectrum (𝓞 k),
      AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k)) : Set (H1 k A) :=
  {c | (∀ v : InfinitePlace k, H1.res (jinf v) c = H1.zero _ A) ∧
       (∀ v : HeightOneSpectrum (𝓞 k), H1.res (jfin v) c = H1.zero _ A)}

/-- **Claim (`ShaAV`).** For every number field `k`, every abelian variety `A` over `k` (and every
choice of embeddings `k̄ → k̄_v`), `Ш(A/k)` is finite. -/
theorem reading_shaav_finite (k : Type u) [Field k] [NumberField k] (A : AbelianVariety k)
    (jinf : ∀ v : InfinitePlace k, AlgebraicClosure k →ₐ[k] AlgebraicClosure v.Completion)
    (jfin : ∀ v : HeightOneSpectrum (𝓞 k),
      AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k)) :
    (Sha A jinf jfin).Finite := sorry

end ReaderShaAVA

/-!
## Reader A: choices and justification

**Abelian variety.** `AbelianVariety k` bundles `X : Over (Spec (CommRingCat.of k))` (a `k`-scheme
`X.left → Spec k`) with `GrpObj X`. Here `Over (Spec k)` has Mathlib's cartesian monoidal
structure (`AlgebraicGeometry.Pullbacks`: `Over.cartesianMonoidalCategory`, so `⊗` is `×_{Spec k}`
and the unit is `Spec k`). So `GrpObj X` is exactly `m : A ×ₖ A → A`, `inv : A → A`,
`e : Spec k → A`, all `k`-morphisms, with the group axioms. "Variety" is
`GeometricallyIntegral X.hom` (Mathlib: every base change to a field is integral), plus
`IsSeparated`, `LocallyOfFiniteType` and `QuasiCompact` (finite type = both). "Complete" is
`IsProper X.hom`. Mathlib's `IsProper` already contains separatedness and locally-finite-type, and
universally closed implies quasi-compact. So those three fields repeat the definition and add no
hypothesis. I did not assume commutativity or smoothness. (Mathlib proves commutativity:
`isCommMonObj_of_isProper_of_geometricallyIntegral`.)

**Points and Galois action.** `Points A R := specOver k R ⟶ A.X`, i.e. morphisms of `k`-schemes
`Spec R → A`, where `specOver k R = Over.mk (Spec.map (algebraMap k R))`. The group structure is
Mathlib's `Hom.group`, written `P * Q = lift P Q ≫ μ`. A `k`-algebra map `φ : R → S` gives
`Points.map A φ : A(R) →* A(S)`, `P ↦ Spec(φ) ≫ P`, and this is functorial (`Points.map_comp`).
For a field `F ⊇ k` with `F̄ = AlgebraicClosure F` (a `k`-algebra through `k → F → F̄`),
`σ ∈ Field.absoluteGaloisGroup F` acts by `act A σ = Points.map A σ|_k`. This is a left action
(`act_mul`) by group homomorphisms.

**H¹.** I wrote my own cocycles, not Mathlib's `groupCohomology`/`continuousCohomology`.
`Cocycle F A` is a map `f : Gal(F̄/F) → A(F̄)` with `IsLocallyConstant f` and
`f(στ) = f(σ) · σ(f(τ))`. `IsLocallyConstant` means continuous from the Krull topology
(`krullTopology`, the instance on `absoluteGaloisGroup`) to the discrete topology. `H1 F A` is the
quotient by `g ~ f ⇔ ∃ b, g(σ) = b⁻¹ f(σ) σ(b)` (I proved this is an equivalence relation). I used
multiplicative, non-abelian notation so that commutativity need not be assumed. Since `A(F̄)` is
in fact commutative, this is the usual `H¹(Gal(F̄/F), A(F̄))`: `b⁻¹ f(σ) σ(b) = f(σ)·(σb/b)`. The
neutral class is `H1.zero` = `[σ ↦ 1]`. The kernel of a group map `H¹(k) → H¹(k_v)` is the preimage
of the neutral class, which is how `Sha` is written.

**Places and local fields.** Infinite places are `NumberField.InfinitePlace k`, with
`k_v = v.Completion` (`NumberField.InfinitePlace.Completion`, ℝ or ℂ). Finite places are
`IsDedekindDomain.HeightOneSpectrum (𝓞 k)` (the nonzero primes of `𝓞 k`), with
`k_v = v.adicCompletion k`. In both cases `k̄_v = AlgebraicClosure k_v`, and the `k`-algebra
structures are Mathlib's instances. The local points `A(k̄_v)` are `Points A (AlgebraicClosure k_v)`,
i.e. `k`-morphisms `Spec k̄_v → A`, which is the same as `A_{k_v}(k̄_v)`. `Sha` asks for the local
condition at every infinite place and at every finite place, a conjunction over two nonempty index
types.

**Maps.** An embedding `j : k̄ →ₐ[k] k̄_v` makes `k̄_v` a `k̄`-algebra with
`IsScalarTower k k̄ k̄_v`. `galRes j` is then Mathlib's `Field.absoluteGaloisGroup.mapOfAlgebra k k_v`,
which sends `σ` to the unique `τ ∈ Gal(k̄/k)` with `j ∘ τ = σ ∘ j` (`galRes_spec`). It is a
continuous homomorphism. `A(k̄) → A(k̄_v)` is `Points.map A j`. A cocycle restricts as
`σ ↦ j_*(f(galRes j σ))`. I proved the cocycle and coboundary conditions are preserved
(`galRes_equivariant`), so `H1.res j : H¹(k, A) → H¹(k_v, A)` is a well-defined map. On the choice
of embedding, the theorem quantifies over every family `jinf`, `jfin` of embeddings, so it claims
finiteness for every choice. Mathematically this is harmless: two embeddings differ by some
`τ ∈ Gal(k̄/k)`, which acts trivially on `H¹(k, A)`. So `Ш` does not depend on the choice, and "for
all choices" is equivalent to "for one choice".

**Quantifier.** `∀ (k : Type u) [Field k] [NumberField k] (A : AbelianVariety k) jinf jfin,
(Sha A jinf jfin).Finite`, polymorphic in the universe `u`.

**Junk values.**
- `H1 k A` is a real quotient of continuous cocycles, not a `Subsingleton` by construction. For
  instance, for an elliptic curve over ℚ, `H¹(ℚ, E)` is infinite.
- `Sha` is the preimage of the neutral class under genuine restriction maps. Neither the maps nor
  the target are trivial: `H¹(k_v, A)` is a quotient of nontrivial data, and the maps are built
  from `mapOfAlgebra` and `Spec.map j`. So `Sha` is not `H1 k A` by construction, and it is not
  `{0}` by construction either. Its finiteness is exactly the content of the conjecture.
- Neither index set is empty. A number field has at least one infinite place, and `𝓞 k` has
  infinitely many height-one primes. An empty index set would make `Sha = H¹(k, A)`, which would
  make the claim false, not trivially true.
- The structure is satisfiable, and it is not satisfied by every scheme. `Spec k` with its trivial
  group structure is a (zero-dimensional) abelian variety, and so is any elliptic curve. A
  non-proper or non-geometrically-integral `k`-group scheme is excluded, for example `𝔾ₘ`, `𝔾ₐ`,
  or `μ_n` over a field of characteristic dividing `n`. I did not formalize the `Spec k` example:
  `GeometricallyIntegral (𝟙 _)` is not found by instance search.
- `Set.Finite` is applied to a subset of a type (`H1 k A`) that is not finite in general.
-/
