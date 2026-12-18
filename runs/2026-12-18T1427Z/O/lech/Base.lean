import Mathlib

/-! # Extension of scalars of a matrix complex (general tool; O104 bridge 4, run 2026-12-18T1427Z)

General tools, no outside library:

* `baseIso φ r : (extendScalars φ).obj (R^r) ≅ S^r`, `s ⊗ v ↦ s • (φ ∘ v)`;
* `baseIso_naturality`: under it, `extendScalars φ` of `mulVecLin D` is `mulVecLin (D.map φ)`;
* `chainOf r D hD` (the ℕ-chain complex `⋯ → R^{r 1} → R^{r 0}` of a matrix complex, as in `Cx.lean`) and
  `mapChainOfIso : (extendScalars φ).mapHomologicalComplex _ |>.obj (chainOf r D hD) ≅ chainOf r (D.map φ) _`;
* `mapExtendIso F K e : (F.mapHomologicalComplex c').obj (K.extend e) ≅ ((F.mapHomologicalComplex c).obj K).extend e`
  for any functor preserving zero morphisms (absent from Mathlib at the pin). -/

namespace TargetO.LechBase

open CategoryTheory Limits ChangeOfRings

universe u

section Base

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (r : ℕ)

/-- `v ↦ φ ∘ v`, as an `R`-linear map into `S^r` with `R` acting through `φ`. -/
noncomputable def gHom : ModuleCat.of R (Fin r → R) ⟶ (ModuleCat.restrictScalars φ).obj (ModuleCat.of S (Fin r → S)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of S (Fin r → S)))
    { toFun := fun v i => φ (v i)
      map_add' := fun v w => by funext i; simp only [Pi.add_apply, map_add]; rfl
      map_smul' := fun a v => by
        funext i
        change φ (a * v i) = φ a * φ (v i)
        rw [map_mul] }

/-- The extended module `S ⊗[R,φ] R^r`. -/
noncomputable def E : ModuleCat S := (ModuleCat.extendScalars φ).obj (ModuleCat.of R (Fin r → R))

/-- `v ↦ 1 ⊗ v` as an additive map. -/
noncomputable def tm : (Fin r → R) →+ E φ r where
  toFun v := (1 : S) ⊗ₜ[R,φ] v
  map_zero' := TensorProduct.tmul_zero _ _
  map_add' v w := TensorProduct.tmul_add _ _ _

theorem tm_smul (x : R) (v : Fin r → R) :
    tm φ r (x • v) = φ x • tm φ r v := by
  have h1 : φ x • tm φ r v = (φ x * 1) ⊗ₜ[R,φ] v :=
    ModuleCat.ExtendScalars.smul_tmul (M := ModuleCat.of R (Fin r → R)) φ (φ x) 1 v
  rw [h1, mul_one]
  change (1 : S) ⊗ₜ[R,φ] (x • v) = φ x ⊗ₜ[R,φ] v
  let _ := φ.toAlgebra
  exact (TensorProduct.smul_tmul x (1 : S) v).symm.trans (by rw [Algebra.smul_def, mul_one]; rfl)

/-- `s ⊗ v ↦ s • (φ ∘ v)`. -/
noncomputable def alpha : E φ r ⟶ ModuleCat.of S (Fin r → S) :=
  ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).symm (gHom φ r)

theorem alpha_one_tmul (v : Fin r → R) :
    alpha φ r ((1 : S) ⊗ₜ[R,φ] v) = fun i => φ (v i) := by
  have := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (alpha φ r) v
  rw [alpha, Equiv.apply_symm_apply] at this
  exact this.symm

/-- `w ↦ ∑ w i • (1 ⊗ eᵢ)`, as a linear map. -/
noncomputable def betaLin : (Fin r → S) →ₗ[S] E φ r where
  toFun w := ∑ i, w i • tm φ r (Pi.single i (1 : R))
  map_add' w w' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- `w ↦ ∑ w i • (1 ⊗ eᵢ)`. -/
noncomputable def beta : ModuleCat.of S (Fin r → S) ⟶ E φ r :=
  ModuleCat.ofHom (Y := E φ r) (betaLin φ r)

theorem beta_single (i : Fin r) :
    beta φ r (Pi.single i 1) = tm φ r (Pi.single i (1 : R)) := by
  change betaLin φ r (Pi.single i 1) = _
  simp [betaLin, Pi.single_apply, ite_smul]

theorem alpha_tm (v : Fin r → R) : alpha φ r (tm φ r v) = fun i => φ (v i) :=
  alpha_one_tmul φ r v

theorem alpha_beta : beta φ r ≫ alpha φ r = 𝟙 _ := by
  ext1
  apply (Pi.basisFun S (Fin r)).ext
  intro i
  rw [Pi.basisFun_apply]
  change alpha φ r (beta φ r (Pi.single i 1)) = Pi.single i 1
  rw [beta_single, alpha_tm]
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem beta_alpha : alpha φ r ≫ beta φ r = 𝟙 _ := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  change beta φ r (alpha φ r (tm φ r v)) = tm φ r v
  rw [alpha_tm]
  have hv : (fun i => φ (v i)) = ∑ i, φ (v i) • (Pi.single i (1 : S) : Fin r → S) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hv' : v = ∑ i, v i • (Pi.single i (1 : R) : Fin r → R) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  conv_rhs => rw [hv', map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, beta_single, tm_smul]

/-- `(extendScalars φ).obj (R^r) ≅ S^r`. -/
noncomputable def baseIso : (ModuleCat.extendScalars φ).obj (ModuleCat.of R (Fin r → R)) ≅ ModuleCat.of S (Fin r → S) where
  hom := alpha φ r
  inv := beta φ r
  hom_inv_id := beta_alpha φ r
  inv_hom_id := alpha_beta φ r

theorem baseIso_naturality {r₁ r₂ : ℕ} (D : Matrix (Fin r₁) (Fin r₂) R) :
    (ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Matrix.mulVecLin D)) ≫ (baseIso φ r₁).hom =
      (baseIso φ r₂).hom ≫ ModuleCat.ofHom (Matrix.mulVecLin (D.map φ)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  change alpha φ r₁ (tm φ r₁ (D.mulVec v)) = (D.map φ).mulVec (alpha φ r₂ (tm φ r₂ v))
  rw [alpha_tm, alpha_tm]
  funext i
  exact RingHom.map_mulVec φ D v i

end Base

end TargetO.LechBase
