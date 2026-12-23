import Mathlib

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

universe u

namespace ReaderFFBSDB


structure CurveData where
  k : Type u
  [field : Field k]
  [finite : Finite k]
  C : Scheme.{u}
  [integral : IsIntegral C]
  str : C ⟶ Spec (CommRingCat.of k)
  smooth1 : SmoothOfRelativeDimension 1 str
  proper : IsProper str
  geomInt : GeometricallyIntegral str
  dvr : ∀ x : C, IsClosed ({x} : Set C) → IsDiscreteValuationRing (C.presheaf.stalk x)

attribute [instance] CurveData.field CurveData.finite CurveData.integral

namespace CurveData
variable (D : CurveData.{u})

abbrev K : Type u := ↥D.C.functionField

abbrev Place : Type u := {x : D.C // IsClosed ({x} : Set D.C)}

instance (x : D.Place) : IsDiscreteValuationRing (D.C.presheaf.stalk x.1) := D.dvr x.1 x.2

abbrev R (x : D.Place) : Type u := ↥(D.C.presheaf.stalk x.1)

noncomputable def hv (x : D.Place) : IsDedekindDomain.HeightOneSpectrum (D.R x) :=
  IsDiscreteValuationRing.maximalIdeal (D.R x)

abbrev Kv (x : D.Place) : Type u := (D.hv x).adicCompletion D.K

noncomputable abbrev qv (x : D.Place) : ℕ := Nat.card (IsLocalRing.ResidueField (D.R x))

noncomputable abbrev q : ℕ := Nat.card D.k

end CurveData


structure AbelianVariety (K : Type u) [Field K] where
  X : Over (Spec (CommRingCat.of K))
  [grp : GrpObj X]
  proper : IsProper X.hom
  geomInt : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety.grp

section Points
variable {K : Type u} [Field K]

noncomputable abbrev specOver (K : Type u) [Field K] (L : Type u) [CommRing L] [Algebra K L] :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

theorem AbelianVariety.isComm (A : AbelianVariety K) : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.geomInt
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

instance (A : AbelianVariety K) : IsCommMonObj A.X := A.isComm

/-- `A(L)` as an additive commutative group. -/
abbrev AP (A : AbelianVariety K) (L : Type u) [CommRing L] [Algebra K L] : Type u :=
  Additive (specOver K L ⟶ A.X)

variable {L L' : Type u} [CommRing L] [CommRing L'] [Algebra K L] [Algebra K L']

noncomputable def specMap (σ : L →ₐ[K] L') : specOver K L' ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    simp only [Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    simp)

noncomputable def ptMap (A : AbelianVariety K) (σ : L →ₐ[K] L') : AP A L →+ AP A L' where
  toFun P := Additive.ofMul (specMap σ ≫ P.toMul)
  map_zero' := by
    show Additive.ofMul (specMap σ ≫ (1 : specOver K L ⟶ A.X)) = 0
    rw [MonObj.comp_one]; rfl
  map_add' P Q := by
    show Additive.ofMul (specMap σ ≫ (P.toMul * Q.toMul)) = _
    rw [MonObj.comp_mul]; rfl

end Points

section Galois
variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- Action of `g ∈ Aut(L/K)` on `A(L)`: `P ↦ P ∘ Spec g`. -/
noncomputable def galAct {L : Type u} [Field L] [Algebra K L] (g : L ≃ₐ[K] L) :
    AP A L →+ AP A L :=
  ptMap A g.toAlgHom

/-- A continuous (= locally constant, `A(L)` discrete) 1-cocycle of `Aut(L/K)` in `A(L)`. -/
def IsCocycle {L : Type u} [Field L] [Algebra K L] (f : (L ≃ₐ[K] L) → AP A L) : Prop :=
  IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + galAct A g (f h)

/-- `lim_n A(L)[ℓⁿ]` along multiplication by `ℓ`, as a subgroup of sequences. -/
def TateGroup (ℓ : ℕ) (L : Type u) [Field L] [Algebra K L] : AddSubgroup (ℕ → AP A L) where
  carrier := {x | x 0 = 0 ∧ ∀ n, ℓ • x (n + 1) = x n}
  zero_mem' := ⟨rfl, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨hx0, hx⟩ ⟨hy0, hy⟩
    refine ⟨by simp [hx0, hy0], fun n => ?_⟩
    simp [smul_add, hx n, hy n]
  neg_mem' := by
    rintro x ⟨hx0, hx⟩
    refine ⟨by simp [hx0], fun n => ?_⟩
    simp [hx n]

variable {A}

noncomputable def TateGroup.act {ℓ : ℕ} {L : Type u} [Field L] [Algebra K L] (g : L ≃ₐ[K] L) :
    TateGroup A ℓ L →+ TateGroup A ℓ L :=
  AddMonoidHom.mk' (fun x => ⟨fun n => galAct A g (x.1 n), by
      refine ⟨?_, fun n => ?_⟩
      · simp [x.2.1]
      · rw [← map_nsmul, x.2.2 n]⟩)
    (fun x y => by ext n; simp)

variable (A)

/-- The pinned `V_ℓ A(L)` with its `G`-action. -/
structure TateData (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L]
    (G : Type u) [Group G] (act : G →* (L ≃ₐ[K] L)) where
  V : Type u
  [acg : AddCommGroup V]
  [mod : Module ℚ_[ℓ] V]
  [fin : Module.Finite ℚ_[ℓ] V]
  incl : TateGroup A ℓ L →+ V
  injective : Function.Injective incl
  spans : Submodule.span ℚ_[ℓ] (Set.range incl) = ⊤
  lattice : ∃ s : Finset V,
    letI : Module ℤ_[ℓ] V := Module.compHom V (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
    (Set.range incl) = (Submodule.span ℤ_[ℓ] (s : Set V) : Set V)
  ρ : G →* (V ≃ₗ[ℚ_[ℓ]] V)
  equivariant : ∀ (g : G) (x : TateGroup A ℓ L), incl (TateGroup.act (act g) x) = ρ g (incl x)

attribute [instance] TateData.acg TateData.mod TateData.fin

end Galois

end ReaderFFBSDB
