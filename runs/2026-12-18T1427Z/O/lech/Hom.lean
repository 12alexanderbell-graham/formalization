import Mathlib
import Closure.LechCx
import Closure.LechBase

/-! # Homology and base change of a matrix complex; functors commute with extend (general tool; O104 bridges 3-4, run 2026-12-18T1427Z)

* `mapExtendIso F K e`: a functor preserving zero morphisms commutes with extending a complex along an embedding
  of complex shapes (general; absent from Mathlib at the pin).
* `mapChainOfIso φ`: extension of scalars along `φ` of the matrix chain complex is the matrix chain complex of the
  entrywise images `(D i).map φ` (from `LechBase.baseIso`).
* `mapCochainOfIso φ`: the same for the ℤ-indexed cochain complex `LechCx.cochainOf` (OpenAI's shape).
* `homologyEquiv`: the homology of `cochainOf r D hD` in degree `-i` is `Z_i ⧸ B_i` as a module, where `Z_0 = ⊤`,
  `Z_{j+1} = ker (D j)`, `B_i = range (D i)`: the readers' explicit homology. -/

namespace TargetO.LechHom

open CategoryTheory Limits HomologicalComplex

universe u

section MapExtend

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [HasZeroObject D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (K : HomologicalComplex C c) (e : c.Embedding c')
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The components of `mapExtendIso`. -/
noncomputable def mapXIso : ∀ (i : Option ι),
    F.obj (extend.X K i) ≅ extend.X ((F.mapHomologicalComplex c).obj K) i
  | some _ => Iso.refl _
  | none => IsZero.iso (F.map_isZero (extend.isZero_X K rfl)) (extend.isZero_X _ rfl)

theorem mapXIso_hom_d : ∀ (i j : Option ι),
    F.map (extend.d K i j) ≫ (mapXIso K F j).hom =
      (mapXIso K F i).hom ≫ extend.d ((F.mapHomologicalComplex c).obj K) i j
  | none, _ => by simp [extend.d_none_eq_zero]
  | some i, some j => by
      dsimp [mapXIso, extend.d]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  | some _, none => by simp [extend.d_none_eq_zero']

/-- `F (K.extend e) ≅ (F K).extend e`. -/
noncomputable def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅ ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (fun i' => mapXIso K F (e.r i'))
    (fun i' j' _ => (mapXIso_hom_d K F (e.r i') (e.r j')).symm)

end MapExtend

section Frob

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ → ℕ)
  (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (hD : ∀ i, D i * D (i + 1) = 0)

include hD in
theorem hD_map : ∀ i, (D i).map φ * (D (i + 1)).map φ = 0 := fun i => by
  rw [← Matrix.map_mul, hD i, Matrix.map_zero _ (map_zero φ)]

/-- Extension of scalars of the matrix chain complex. -/
noncomputable def mapChainOfIso :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex _).obj (LechCx.chainOf r D hD) ≅
      LechCx.chainOf r (fun i => (D i).map φ) (hD_map φ r D hD) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => LechBase.baseIso φ (r n)) (by
    intro i j hij
    obtain rfl : i = j + 1 := hij.symm
    simp only [Functor.mapHomologicalComplex_obj_d, LechCx.chainOf, ChainComplex.of_d]
    exact (LechBase.baseIso_naturality φ (D j)).symm)

/-- Extension of scalars of the ℤ-indexed cochain complex (OpenAI's `frobeniusComplex` when `φ` is Frobenius). -/
noncomputable def mapCochainOfIso :
    ((ModuleCat.extendScalars φ).mapHomologicalComplex _).obj (LechCx.cochainOf r D hD) ≅
      LechCx.cochainOf r (fun i => (D i).map φ) (hD_map φ r D hD) :=
  mapExtendIso (LechCx.chainOf r D hD) ComplexShape.embeddingDownNat (ModuleCat.extendScalars φ) ≪≫
    (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat S)).mapIso (mapChainOfIso φ r D hD)

end Frob

section Homology

variable {R : Type u} [CommRing R]

/-- The homology of a short complex of modules is `ker g ⧸ (range f ∩ ker g)`. -/
noncomputable def shortHomologyEquiv (S : ShortComplex (ModuleCat.{u} R)) :
    S.homology ≃ₗ[R] (LinearMap.ker S.g.hom ⧸
      Submodule.comap (LinearMap.ker S.g.hom).subtype (LinearMap.range S.f.hom)) :=
  S.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _)

/-- Changing the cycle and boundary submodules along equalities. -/
noncomputable def quotCongr {M : Type*} [AddCommGroup M] [Module R M] {Z Z' B B' : Submodule R M}
    (h : Z = Z') (hB : B = B') :
    (↥Z ⧸ Submodule.comap Z.subtype B) ≃ₗ[R] (↥Z' ⧸ Submodule.comap Z'.subtype B') := by
  subst h hB; exact LinearEquiv.refl R _

variable (r : ℕ → ℕ) (D : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (hD : ∀ i, D i * D (i + 1) = 0)

/-- The readers' cycles: everything in degree 0, `ker (D j)` in degree `j + 1`. -/
def cyc : (i : ℕ) → Submodule R (Fin (r i) → R)
  | 0 => ⊤
  | j + 1 => LinearMap.ker (Matrix.mulVecLin (D j))

/-- The readers' boundaries. -/
def bnd (i : ℕ) : Submodule R (Fin (r i) → R) := LinearMap.range (Matrix.mulVecLin (D i))

/-- Homology of the ℕ-chain complex in degree `i` is `Z_i ⧸ B_i`. -/
noncomputable def chainHomologyEquiv : (i : ℕ) →
    (LechCx.chainOf r D hD).homology i ≃ₗ[R] (↥(cyc r D i) ⧸ Submodule.comap (cyc r D i).subtype (bnd r D i))
  | 0 =>
    ((LechCx.chainOf r D hD).homologyIsoSc' 1 0 0 (by simp) (by simp)).toLinearEquiv ≪≫ₗ
      shortHomologyEquiv _ ≪≫ₗ quotCongr (by
        change LinearMap.ker ((LechCx.chainOf r D hD).d 0 0).hom = ⊤
        rw [(LechCx.chainOf r D hD).shape 0 0 (by simp), ModuleCat.hom_zero, LinearMap.ker_zero]) (by
        change LinearMap.range ((LechCx.chainOf r D hD).d (0 + 1) 0).hom = bnd r D 0
        simp only [LechCx.chainOf, ChainComplex.of_d, ModuleCat.hom_ofHom]
        rfl)
  | j + 1 =>
    ((LechCx.chainOf r D hD).homologyIsoSc' (j + 2) (j + 1) j (by simp) (by simp)).toLinearEquiv ≪≫ₗ
      shortHomologyEquiv _ ≪≫ₗ quotCongr (by
        change LinearMap.ker ((LechCx.chainOf r D hD).d (j + 1) j).hom = cyc r D (j + 1)
        simp only [LechCx.chainOf, ChainComplex.of_d, ModuleCat.hom_ofHom]
        rfl) (by
        change LinearMap.range ((LechCx.chainOf r D hD).d (j + 1 + 1) (j + 1)).hom = bnd r D (j + 1)
        simp only [LechCx.chainOf, ChainComplex.of_d, ModuleCat.hom_ofHom]
        rfl)

/-- Homology of the ℤ-indexed cochain complex in degree `-i` is `Z_i ⧸ B_i`. -/
noncomputable def homologyEquiv (i : ℕ) :
    (LechCx.cochainOf r D hD).homology (-(i : ℤ)) ≃ₗ[R]
      (↥(cyc r D i) ⧸ Submodule.comap (cyc r D i).subtype (bnd r D i)) :=
  ((LechCx.chainOf r D hD).extendHomologyIso ComplexShape.embeddingDownNat (j := i) rfl).toLinearEquiv ≪≫ₗ
    chainHomologyEquiv r D hD i

/-- Homology vanishes in positive degrees. -/
theorem isZero_homology_pos (j : ℤ) (hj : 0 < j) : IsZero ((LechCx.cochainOf r D hD).homology j) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  apply HomologicalComplex.extend_exactAt
  intro n hn
  change -(n : ℤ) = j at hn
  omega

end Homology

end TargetO.LechHom
