import Mathlib

/-!
C' (corrected reader C, NOT a blind reading: reader C's file with one change, the Galois action, see `actPt`) of
the claim `ShaAV`. Original: blind reading C: for every number field `k` and every abelian variety `A/k`,
`Ш(A/k)` is finite. Definitions are written from the standard textbook definitions; see the
comment block at the end for the justification of each choice.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry

-- Cartesian monoidal structure on `Over S` given by fibre products over `S`.
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

namespace ReaderShaAVCp

noncomputable section

variable (k : Type) [Field k]

/-- An abelian variety over `k`: a geometrically integral variety `A` over `k` that is separated,
of finite type and proper over `k`, together with a group-object structure in the cartesian
monoidal category `Over (Spec k)` (fibre products over `Spec k`). -/
structure AbelianVariety where
  A : Over (Spec (CommRingCat.of k))
  grp : GrpObj A
  geomIntegral : GeometricallyIntegral A.hom
  separated : AlgebraicGeometry.IsSeparated A.hom
  finiteType : LocallyOfFiniteType A.hom
  quasiCompact : QuasiCompact A.hom
  proper : AlgebraicGeometry.IsProper A.hom

attribute [instance] AbelianVariety.grp

variable {k}

/-- The object `Spec R` over `Spec k` for a `k`-algebra `R`. -/
abbrev homT (R : Type) [CommRing R] [Algebra k R] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- The `R`-points `A(R)` = morphisms `Spec R ⟶ A` over `Spec k`. Its group structure is the
`Hom.group` instance for the group object `A` in the cartesian monoidal category `Over (Spec k)`. -/
abbrev Pt (V : AbelianVariety k) (R : Type) [CommRing R] [Algebra k R] : Type :=
  homT R ⟶ V.A

variable (k)

/-- A `k`-algebra map `emb : R → S` induces `A(R) → A(S)` by precomposition with `Spec S → Spec R`. -/
def ptMap (V : AbelianVariety k) {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (emb : R →ₐ[k] S) (p : Pt V R) : Pt V S :=
  (Over.homMk (Spec.map (CommRingCat.ofHom (emb : R →+* S)))
    (by
      simp only [homT, Over.mk_hom]
      rw [← Spec.map_comp]
      congr 1
      ext x
      simp) : homT S ⟶ homT R) ≫ p

/-- The action of `σ ∈ Aut_k(R)` on `A(R)`: `σ • p = Spec(σ) ≫ p` (a left action).
(C': reader C's text with `σ.symm` replaced by `σ`, run 2026-12-23T0627Z, after the referee's verdict
`runs/2026-12-23T0627Z/O/shaav/referee/REFEREE.md`: reader C DEFECT (Translation). Nothing else changed.) -/
def actPt (V : AbelianVariety k) {R : Type} [CommRing R] [Algebra k R] (σ : R ≃ₐ[k] R)
    (p : Pt V R) : Pt V R :=
  (Over.homMk (Spec.map (CommRingCat.ofHom (σ : R →+* R)))
    (by
      simp only [homT, Over.mk_hom]
      rw [← Spec.map_comp]
      congr 1
      ext x
      simp) : homT R ⟶ homT R) ≫ p

/-- Continuous 1-cocycles `Gal(k̄/k) → A(k̄)` (Krull topology on the Galois group, discrete
topology on `A(k̄)`), with `f(στ) = f(σ) · σ(f(τ))`. Here `k̄ = AlgebraicClosure k`. -/
def Cocycle (V : AbelianVariety k) : Type :=
  {f : Field.absoluteGaloisGroup k → Pt V (AlgebraicClosure k) //
    @Continuous (Field.absoluteGaloisGroup k) (Pt V (AlgebraicClosure k))
      (inferInstance) ⊥ f ∧
    ∀ σ τ : Field.absoluteGaloisGroup k,
      f (σ * τ) = f σ * actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
        (f τ)}

/-- Cohomologous cocycles: `g(σ) = a⁻¹ · f(σ) · σ(a)`. -/
def CohomRel (V : AbelianVariety k) (f g : Cocycle k V) : Prop :=
  ∃ a : Pt V (AlgebraicClosure k), ∀ σ : Field.absoluteGaloisGroup k,
    g.1 σ = a⁻¹ * f.1 σ * actPt k V (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) a

/-- `H¹(k, A)` = continuous cocycles modulo coboundaries (a `Quot`, which needs no proof since
`CohomRel` is already an equivalence relation). -/
def H1 (V : AbelianVariety k) : Type := Quot (CohomRel k V)

/-- Local triviality at a place with completion `F` (a `k`-field), using the embedding
`emb : k̄ → F̄` over `k`. The local cocycle is `τ ↦ emb_*(f(σ))` for every pair `(σ, τ)` with
`emb ∘ σ = τ ∘ emb`, where `τ ∈ Gal(F̄/F)` acts on `A(F̄)` through `τ|_{k̄}`; the class is trivial iff
this local cocycle is a coboundary. -/
def LocTriv (V : AbelianVariety k) (F : Type) [Field F] [Algebra k F]
    (emb : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) (f : Cocycle k V) : Prop :=
  ∃ a : Pt V (AlgebraicClosure F), ∀ (σ : Field.absoluteGaloisGroup k)
    (τ : Field.absoluteGaloisGroup F),
    (∀ x : AlgebraicClosure k,
      emb ((show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ) x) =
        ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from τ) (emb x))) →
    ptMap k V emb (f.1 σ) =
      a⁻¹ * actPt k V ((show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from τ).restrictScalars k) a

/-- `Ш(A/k)`: the classes of global cocycles that are locally trivial at every place
(finite places via `HeightOneSpectrum`, infinite places via `InfinitePlace`), for the given
families of embeddings `ef`, `ei`. As a set of classes it is the kernel of
`H¹(k,A) → ∏_v H¹(k_v,A)`. -/
def Sha [NumberField k] (V : AbelianVariety k)
    (ef : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k),
      AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k))
    (ei : ∀ w : NumberField.InfinitePlace k,
      AlgebraicClosure k →ₐ[k] AlgebraicClosure w.Completion) : Set (H1 k V) :=
  Quot.mk (CohomRel k V) ''
    {f : Cocycle k V | (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k),
        LocTriv k V (v.adicCompletion k) (ef v) f) ∧
      (∀ w : NumberField.InfinitePlace k, LocTriv k V w.Completion (ei w) f)}

/-- The claim `ShaAV` (C': stated as a `Prop` definition, no `sorry` in a closure module, as the C' of O58,
`runs/2026-12-19T2027Z/O/finitistic/referee/ReaderCprime.lean`; reader C's text has `theorem … := sorry`, same statement). -/
def reading_shaav_finite : Prop :=
    ∀ (k : Type) [Field k] [NumberField k] (V : AbelianVariety k)
      (ef : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k),
        AlgebraicClosure k →ₐ[k] AlgebraicClosure (v.adicCompletion k))
      (ei : ∀ w : NumberField.InfinitePlace k,
        AlgebraicClosure k →ₐ[k] AlgebraicClosure w.Completion),
      (Sha k V ef ei).Finite

end

end ReaderShaAVCp

/-!
## Justification (reader C)

- Abelian variety: `AbelianVariety k` is a `k`-object `A` of `Over (Spec k)` (Mathlib
  `CategoryTheory.Over`) with `GrpObj A` in the cartesian monoidal structure
  `Over.cartesianMonoidalCategory` (fibre products over `Spec k`, unit `Over.mk (𝟙 (Spec k))`).
  "Variety": `GeometricallyIntegral A.hom` (Mathlib's geometric integrality of the structure map);
  "separated", "finite type", "quasi-compact", "complete" = `IsSeparated`, `LocallyOfFiniteType`,
  `QuasiCompact`, `IsProper` of `A.hom`. Commutativity is not assumed (it is a theorem).
- Points: `Pt V R = (homT R ⟶ V.A)` in `Over (Spec k)`, i.e. `k`-morphisms `Spec R → A`; the group
  law is Mathlib's `Hom.group` (scoped instance under `open CategoryTheory.MonObj`).
- Galois action: `Gal(k̄/k) = Field.absoluteGaloisGroup k` (with its Krull topology), acting on
  `A(k̄)` by `σ • p = Spec(σ⁻¹) ≫ p` (`actPt`), a left action. `k̄` is `AlgebraicClosure k`.
- H¹: own definition. Cocycles are continuous functions (Krull topology on the source, `⊥` =
  discrete topology on `A(k̄)`) satisfying `f(στ) = f(σ)·σ(f(τ))`; cohomologous via
  `g(σ) = a⁻¹ f(σ) σ(a)`; `H1 = Quot CohomRel` (no equivalence proof needed; `CohomRel` is an
  equivalence relation mathematically, so `Quot` = `H¹`).
- Places and local fields: finite places `v : IsDedekindDomain.HeightOneSpectrum (𝓞 k)` with
  `k_v = v.adicCompletion k`; infinite places `w : NumberField.InfinitePlace k` with
  `k_w = w.Completion` (ℝ or ℂ). Local closures `AlgebraicClosure k_v`, with the points `A(k̄_v)`
  computed as `k`-points.
- Maps: the embedding `emb : k̄ →ₐ[k] k̄_v` is a parameter (`ef`, `ei`), and `emb_*` on points is
  `ptMap` (precomposition with `Spec emb`). The restriction `Gal(k̄_v/k_v) → Gal(k̄/k)` is not
  built as a function; instead the local cocycle is the pair-relation "for all `σ, τ` with
  `emb ∘ σ = τ ∘ emb`" (each `τ` has a unique such `σ`, since `emb(k̄)` is the algebraic closure of `k`
  in `k̄_v`). `Ш` is defined as the image of the locally-trivial global cocycles in `H¹(k,A)`,
  which is the kernel of the restriction map (class-independent of representative because local
  triviality is invariant under coboundaries). Quantifying over all `ef`, `ei` in the claim makes
  the statement independent of the embedding choice.
- Junk-value check: `Pt` is a genuine Hom-type in `Over (Spec k)` (not a subsingleton: its group
  structure is the one on `k`-points, nontrivial for a nonzero abelian variety). `Ш` is a `Set`
  of `Quot` classes (not a product or kernel that could be trivially the whole group); there are
  `emb` families for which every place contributes its restriction. Places: `HeightOneSpectrum` and
  `InfinitePlace` are nonempty for a number field, so the index sets are not empty.
  `GeometricallyIntegral` and `IsProper` are real conditions (they are not implied by any `Spec`
  alone), so the structure is not satisfied by every scheme. Finiteness is `Set.Finite`, i.e.
  `Finite` of the subtype of `Ш`.
-/
