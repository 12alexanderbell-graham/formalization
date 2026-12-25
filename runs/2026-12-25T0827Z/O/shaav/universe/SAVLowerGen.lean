import Readings.ShaAVA
import Closure.FFUnivSpecNat

/-!
# ShaAV reader A across universes: algebraic closures, Galois groups, points, `H¹` and restriction (row O176; general tool)

Run 2026-12-25T0827Z, first piece of `runs/2026-12-25T0827Z/O/shaav/UNIVERSE_ROUTE.md`. For `e : k₀ ≃+* k` with
`k₀ : Type v`, `k : Type (max v w)`, and fields `F₀`, `F` over them with `eF : F₀ ≃+* F` compatible with `e`, over
VARIABLE fields (PROMPT note of run 0827Z):

* `toF`, `toS`: ShaAV reader A's abelian varieties are FunctionFieldBSD reader A's (and back), so `FFUniv.lowerAV`
  applies: **`lowerS e A`**;
* `acE eF : F₀̄ ≃+* F̄` (Mathlib's `IsAlgClosure.equivOfEquiv`), `galE eF : Gal(F̄/F) ≃* Gal(F₀̄/F₀)`;
  `continuous_galE_symm` (through the reader's own `galRes`, i.e. Mathlib's continuous `mapOfAlgebra`);
* `ptsE`: points of the lowered variety over `F₀̄` are `A`'s over `F̄` (`FFUniv.ptsEquivLower`), `ptsE_act`
  (Galois-equivariant);
* `cocLow`, **`h1Low : H¹(F, A) → H¹(F₀, lowerS e A)`**, `h1Low_zero`, **`h1Low_injective`**.
-/

universe w v

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj

namespace SAVUniv

section Conv
variable {k : Type*} [Field k]

/-- ShaAV reader A's abelian variety as FunctionFieldBSD reader A's. -/
noncomputable def toF (A : ReaderShaAVA.AbelianVariety k) : ReaderFFBSDA.AbelianVariety k where
  X := A.X
  grp := A.grp
  proper := A.proper
  geomInt := A.geomIntegral
  integral := by
    have := A.geomIntegral
    exact GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  noeth := by
    have := A.proper
    exact LocallyOfFiniteType.isLocallyNoetherian A.X.hom

/-- FunctionFieldBSD reader A's abelian variety as ShaAV reader A's. -/
noncomputable def toS (A : ReaderFFBSDA.AbelianVariety k) : ReaderShaAVA.AbelianVariety k where
  X := A.X
  grp := A.grp
  geomIntegral := A.geomInt
  separated := by have := A.proper; infer_instance
  locFiniteType := by have := A.proper; infer_instance
  quasiCompact := by have := A.proper; infer_instance
  proper := A.proper

end Conv

variable {k₀ : Type v} {k : Type (max v w)} [Field k₀] [Field k] (e : k₀ ≃+* k)

/-- **ShaAV reader A's abelian variety over `k`, lowered to `k₀`.** -/
noncomputable def lowerS (A : ReaderShaAVA.AbelianVariety k) : ReaderShaAVA.AbelianVariety k₀ :=
  toS (FFUniv.lowerAV.{w, v} e (toF A))

section Fields

variable {F₀ : Type v} {F : Type (max v w)} [Field F₀] [Field F] (eF : F₀ ≃+* F)

/-- **`F₀̄ ≅ F̄` over `eF`.** -/
noncomputable def acE : AlgebraicClosure F₀ ≃+* AlgebraicClosure F :=
  IsAlgClosure.equivOfEquiv (AlgebraicClosure F₀) (AlgebraicClosure F) eF

theorem acE_alg (a : F₀) : acE.{w, v} eF (algebraMap F₀ (AlgebraicClosure F₀) a) =
    algebraMap F (AlgebraicClosure F) (eF a) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ eF a

/-- `σ ∈ Gal(F̄/F)` conjugated to `F₀̄`. -/
noncomputable def galAut (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀ :=
  { ((acE.{w, v} eF).trans (σ.toRingEquiv.trans (acE.{w, v} eF).symm)) with
    commutes' := fun a => by
      change (acE.{w, v} eF).symm (σ (acE.{w, v} eF (algebraMap F₀ _ a))) = _
      rw [acE_alg, AlgEquiv.commutes, ← acE_alg, RingEquiv.symm_apply_apply] }

/-- `τ ∈ Gal(F₀̄/F₀)` conjugated to `F̄`. -/
noncomputable def galAutInv (τ : AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
  { ((acE.{w, v} eF).symm.trans (τ.toRingEquiv.trans (acE.{w, v} eF))) with
    commutes' := fun a => by
      change acE.{w, v} eF (τ ((acE.{w, v} eF).symm (algebraMap F _ a))) = _
      have : (acE.{w, v} eF).symm (algebraMap F (AlgebraicClosure F) a) =
          algebraMap F₀ (AlgebraicClosure F₀) (eF.symm a) := by
        rw [RingEquiv.symm_apply_eq, acE_alg, RingEquiv.apply_symm_apply]
      rw [this, AlgEquiv.commutes, acE_alg, RingEquiv.apply_symm_apply] }

/-- **`Gal(F̄/F) ≅ Gal(F₀̄/F₀)` along `acE`.** -/
noncomputable def galE : Field.absoluteGaloisGroup F ≃* Field.absoluteGaloisGroup F₀ where
  toFun σ := galAut.{w, v} eF (ReaderShaAVA.toAut σ)
  invFun τ := galAutInv.{w, v} eF (ReaderShaAVA.toAut τ)
  left_inv σ := AlgEquiv.ext fun x => by
    change acE.{w, v} eF ((acE.{w, v} eF).symm (ReaderShaAVA.toAut σ (acE.{w, v} eF ((acE.{w, v} eF).symm x)))) = _
    simp only [RingEquiv.apply_symm_apply]
    rfl
  right_inv τ := AlgEquiv.ext fun x => by
    change (acE.{w, v} eF).symm (acE.{w, v} eF (ReaderShaAVA.toAut τ ((acE.{w, v} eF).symm (acE.{w, v} eF x)))) = _
    simp only [RingEquiv.symm_apply_apply]
    rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    change (acE.{w, v} eF).symm (ReaderShaAVA.toAut σ (ReaderShaAVA.toAut τ (acE.{w, v} eF x))) =
      (acE.{w, v} eF).symm (ReaderShaAVA.toAut σ (acE.{w, v} eF ((acE.{w, v} eF).symm
        (ReaderShaAVA.toAut τ (acE.{w, v} eF x)))))
    rw [RingEquiv.apply_symm_apply]

theorem galE_apply (σ : Field.absoluteGaloisGroup F) (x : AlgebraicClosure F₀) :
    acE.{w, v} eF (ReaderShaAVA.toAut (galE.{w, v} eF σ) x) = ReaderShaAVA.toAut σ (acE.{w, v} eF x) := by
  change acE.{w, v} eF ((acE.{w, v} eF).symm (ReaderShaAVA.toAut σ (acE.{w, v} eF x))) = _
  rw [RingEquiv.apply_symm_apply]

theorem galE_symm_apply (τ : Field.absoluteGaloisGroup F₀) (y : AlgebraicClosure F) :
    ReaderShaAVA.toAut ((galE.{w, v} eF).symm τ) y = acE.{w, v} eF (ReaderShaAVA.toAut τ ((acE.{w, v} eF).symm y)) :=
  rfl

/-- **`galE⁻¹` is continuous** (it is the reader's own `galRes` for `F₀` as an `F`-algebra along `eF⁻¹`, i.e.
Mathlib's continuous `mapOfAlgebra`). -/
theorem continuous_galE_symm : Continuous (galE.{w, v} eF).symm := by
  letI : Algebra F F₀ := eF.symm.toRingHom.toAlgebra
  letI : Algebra (AlgebraicClosure F) (AlgebraicClosure F₀) := (acE.{w, v} eF).symm.toRingHom.toAlgebra
  haveI : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure F₀) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap F₀ (AlgebraicClosure F₀) (eF.symm a) = (acE.{w, v} eF).symm (algebraMap F (AlgebraicClosure F) a)
    rw [eq_comm, RingEquiv.symm_apply_eq, acE_alg, RingEquiv.apply_symm_apply]
  have hc := (Field.absoluteGaloisGroup.mapOfAlgebra F F₀).continuous
  convert hc using 1
  funext τ
  apply AlgEquiv.ext
  intro y
  have hs := AlgEquiv.restrictNormal_commutes ((ReaderShaAVA.toAut τ).restrictScalars F) (AlgebraicClosure F) y
  change (acE.{w, v} eF).symm (ReaderShaAVA.toAut (Field.absoluteGaloisGroup.mapOfAlgebra F F₀ τ) y) =
    ReaderShaAVA.toAut τ ((acE.{w, v} eF).symm y) at hs
  change ReaderShaAVA.toAut ((galE.{w, v} eF).symm τ) y =
    ReaderShaAVA.toAut (Field.absoluteGaloisGroup.mapOfAlgebra F F₀ τ) y
  rw [galE_symm_apply, ← hs, RingEquiv.apply_symm_apply]

end Fields

section Points

variable (A : ReaderShaAVA.AbelianVariety k)
  {F₀ : Type v} {F : Type (max v w)} [Field F₀] [Field F] [Algebra k₀ F₀] [Algebra k F] (eF : F₀ ≃+* F)
  (hF : ∀ a, eF (algebraMap k₀ F₀ a) = algebraMap k F (e a))

include hF in
theorem acE_comp : (algebraMap k (AlgebraicClosure F)).comp e.toRingHom =
    (acE.{w, v} eF).toRingHom.comp (algebraMap k₀ (AlgebraicClosure F₀)) := by
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [IsScalarTower.algebraMap_apply k₀ F₀ (AlgebraicClosure F₀), acE_alg, hF,
    ← IsScalarTower.algebraMap_apply]

/-- **Points of the lowered variety over `F₀̄` are `A`'s over `F̄`, as groups.** -/
noncomputable def ptsE :
    ReaderShaAVA.Points (lowerS.{w, v} e A) (AlgebraicClosure F₀) ≃* ReaderShaAVA.Points A (AlgebraicClosure F) :=
  FFUniv.ptsEquivLower.{w, v} e (toF A) (acE.{w, v} eF) _ _ (acE_comp.{w, v} e eF hF)

/-- **`ptsE` is natural in algebra maps compatible with `acE`.** -/
theorem ptsE_map {G₀ : Type v} {G : Type (max v w)} [Field G₀] [Field G] [Algebra k₀ G₀] [Algebra k G]
    (eG : G₀ ≃+* G) (hG : ∀ a, eG (algebraMap k₀ G₀ a) = algebraMap k G (e a))
    (j₀ : AlgebraicClosure F₀ →ₐ[k₀] AlgebraicClosure G₀) (j : AlgebraicClosure F →ₐ[k] AlgebraicClosure G)
    (hj : ∀ x, acE.{w, v} eG (j₀ x) = j (acE.{w, v} eF x))
    (P : ReaderShaAVA.Points (lowerS.{w, v} e A) (AlgebraicClosure F₀)) :
    ptsE.{w, v} e A eG hG (ReaderShaAVA.Points.map (lowerS.{w, v} e A) j₀ P) =
      ReaderShaAVA.Points.map A j (ptsE.{w, v} e A eF hF P) :=
  FFUniv.ptsEquivLower_ptsMap.{w, v} e (toF A) (acE.{w, v} eF) _ _ (acE_comp.{w, v} e eF hF) (acE.{w, v} eG) _ _
    (acE_comp.{w, v} e eG hG) j₀.toRingHom j.toRingHom (RingHom.ext fun x => (hj x).symm)
    (RingHom.ext fun a => j₀.commutes a) (RingHom.ext fun a => j.commutes a) P

/-- **`ptsE` is Galois-equivariant.** -/
theorem ptsE_act (σ : Field.absoluteGaloisGroup F) (P : ReaderShaAVA.Points (lowerS.{w, v} e A) (AlgebraicClosure F₀)) :
    ptsE.{w, v} e A eF hF (ReaderShaAVA.act (lowerS.{w, v} e A) (galE.{w, v} eF σ) P) =
      ReaderShaAVA.act A σ (ptsE.{w, v} e A eF hF P) :=
  ptsE_map.{w, v} e A eF hF eF hF _ _ (fun x => galE_apply.{w, v} eF σ x) P

theorem ptsE_symm_act (σ : Field.absoluteGaloisGroup F) (Q : ReaderShaAVA.Points A (AlgebraicClosure F)) :
    (ptsE.{w, v} e A eF hF).symm (ReaderShaAVA.act A σ Q) =
      ReaderShaAVA.act (lowerS.{w, v} e A) (galE.{w, v} eF σ) ((ptsE.{w, v} e A eF hF).symm Q) := by
  rw [MulEquiv.symm_apply_eq, ptsE_act, MulEquiv.apply_symm_apply]

/-- **A cocycle of `A` over `F` gives one of the lowered variety over `F₀`.** -/
noncomputable def cocLow (z : ReaderShaAVA.Cocycle F A) : ReaderShaAVA.Cocycle F₀ (lowerS.{w, v} e A) where
  toFun τ := (ptsE.{w, v} e A eF hF).symm (z.toFun ((galE.{w, v} eF).symm τ))
  cont := (z.cont.comp_continuous (continuous_galE_symm.{w, v} eF)).comp _
  cocycle τ τ' := by
    rw [map_mul, z.cocycle, map_mul, ptsE_symm_act, MulEquiv.apply_symm_apply]

/-- **`H¹(F, A) → H¹(F₀, lowerS e A)`.** -/
noncomputable def h1Low : ReaderShaAVA.H1 F A → ReaderShaAVA.H1 F₀ (lowerS.{w, v} e A) :=
  Quotient.map (cocLow.{w, v} e A eF hF) (fun f g ⟨b, hb⟩ => ⟨(ptsE.{w, v} e A eF hF).symm b, fun τ => by
    change (ptsE.{w, v} e A eF hF).symm (g.toFun ((galE.{w, v} eF).symm τ)) =
      ((ptsE.{w, v} e A eF hF).symm b)⁻¹ * (ptsE.{w, v} e A eF hF).symm (f.toFun ((galE.{w, v} eF).symm τ)) *
        ReaderShaAVA.act (lowerS.{w, v} e A) τ ((ptsE.{w, v} e A eF hF).symm b)
    rw [hb, map_mul, map_mul, map_inv]
    congr 1
    have := ptsE_symm_act.{w, v} e A eF hF ((galE.{w, v} eF).symm τ) b
    rw [MulEquiv.apply_symm_apply] at this
    exact this⟩)

theorem h1Low_mk (z : ReaderShaAVA.Cocycle F A) :
    h1Low.{w, v} e A eF hF (Quotient.mk _ z) = Quotient.mk _ (cocLow.{w, v} e A eF hF z) := rfl

/-- `h1Low` sends the neutral class to the neutral class. -/
theorem h1Low_zero : h1Low.{w, v} e A eF hF (ReaderShaAVA.H1.zero F A) = ReaderShaAVA.H1.zero F₀ (lowerS.{w, v} e A) :=
  Quotient.sound ⟨1, fun τ => by
    change (1 : ReaderShaAVA.Points (lowerS.{w, v} e A) (AlgebraicClosure F₀)) =
      1⁻¹ * (ptsE.{w, v} e A eF hF).symm 1 * ReaderShaAVA.act (lowerS.{w, v} e A) τ 1
    simp⟩

/-- **`h1Low` is injective.** -/
theorem h1Low_injective : Function.Injective (h1Low.{w, v} e A eF hF) := by
  intro a b
  induction a using Quotient.ind with | _ z => ?_
  induction b using Quotient.ind with | _ z' => ?_
  intro h
  obtain ⟨b₀, hb₀⟩ := Quotient.exact h
  refine Quotient.sound ⟨ptsE.{w, v} e A eF hF b₀, fun σ => ?_⟩
  have h1 := hb₀ (galE.{w, v} eF σ)
  change (ptsE.{w, v} e A eF hF).symm (z'.toFun ((galE.{w, v} eF).symm (galE.{w, v} eF σ))) =
    b₀⁻¹ * (ptsE.{w, v} e A eF hF).symm (z.toFun ((galE.{w, v} eF).symm (galE.{w, v} eF σ))) *
      ReaderShaAVA.act (lowerS.{w, v} e A) (galE.{w, v} eF σ) b₀ at h1
  rw [MulEquiv.symm_apply_apply] at h1
  have h2 := congrArg (ptsE.{w, v} e A eF hF) h1
  rw [MulEquiv.apply_symm_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, ptsE_act] at h2
  exact h2

end Points

section Res

/-! Restriction along embeddings `k̄ → F̄` (the reader's `H1.res`), moved along the lowering. -/

variable {k₀ : Type v} {k : Type (max v w)} [Field k₀] [Field k] (e : k₀ ≃+* k) (A : ReaderShaAVA.AbelianVariety k)
  {F₀ : Type v} {F : Type (max v w)} [Field F₀] [Field F] [Algebra k₀ F₀] [Algebra k F] (eF : F₀ ≃+* F)
  (hF : ∀ a, eF (algebraMap k₀ F₀ a) = algebraMap k F (e a))
  (hk : ∀ a, e (algebraMap k₀ k₀ a) = algebraMap k k (e a))

/-- **An embedding `k̄ → F̄` over `k` gives one `k₀̄ → F₀̄` over `k₀`.** -/
noncomputable def jLow (hF' : ∀ a, eF (algebraMap k₀ F₀ a) = algebraMap k F (e a))
    (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) :
    AlgebraicClosure k₀ →ₐ[k₀] AlgebraicClosure F₀ :=
  { ((acE.{w, v} eF).symm.toRingHom.comp (j.toRingHom.comp (acE.{w, v} e).toRingHom)) with
    commutes' := fun a => by
      change (acE.{w, v} eF).symm (j (acE.{w, v} e (algebraMap k₀ (AlgebraicClosure k₀) a))) = _
      rw [acE_alg, AlgHom.commutes, RingEquiv.symm_apply_eq]
      exact congrArg (fun f => f a) (acE_comp.{w, v} e eF hF') }

theorem acE_jLow (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) (x : AlgebraicClosure k₀) :
    acE.{w, v} eF (jLow.{w, v} e eF hF j x) = j (acE.{w, v} e x) :=
  RingEquiv.apply_symm_apply _ _

/-- **`galRes` along the lowering.** -/
theorem galRes_jLow (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) (σ : Field.absoluteGaloisGroup F) :
    ReaderShaAVA.galRes (jLow.{w, v} e eF hF j) (galE.{w, v} eF σ) = galE.{w, v} e (ReaderShaAVA.galRes j σ) := by
  apply AlgEquiv.ext
  intro x
  apply (jLow.{w, v} e eF hF j).toRingHom.injective
  change jLow.{w, v} e eF hF j (ReaderShaAVA.toAut (ReaderShaAVA.galRes (jLow.{w, v} e eF hF j) (galE.{w, v} eF σ)) x) =
    jLow.{w, v} e eF hF j (ReaderShaAVA.toAut (galE.{w, v} e (ReaderShaAVA.galRes j σ)) x)
  rw [ReaderShaAVA.galRes_spec]
  apply (acE.{w, v} eF).injective
  rw [galE_apply, acE_jLow, acE_jLow, galE_apply, ReaderShaAVA.galRes_spec]

/-- **`h1Low` commutes with restriction.** -/
theorem h1Low_res (j : AlgebraicClosure k →ₐ[k] AlgebraicClosure F) (c : ReaderShaAVA.H1 k A) :
    ReaderShaAVA.H1.res (jLow.{w, v} e eF hF j) (h1Low.{w, v} e A e hk c) =
      h1Low.{w, v} e A eF hF (ReaderShaAVA.H1.res j c) := by
  induction c using Quotient.ind with | _ f => ?_
  refine Quotient.sound ⟨1, fun τ => ?_⟩
  simp only [inv_one, one_mul, map_one, mul_one]
  change (ptsE.{w, v} e A eF hF).symm (ReaderShaAVA.Points.map A j
      (f.toFun (ReaderShaAVA.galRes j ((galE.{w, v} eF).symm τ)))) =
    ReaderShaAVA.Points.map (lowerS.{w, v} e A) (jLow.{w, v} e eF hF j)
      ((ptsE.{w, v} e A e hk).symm (f.toFun ((galE.{w, v} e).symm
        (ReaderShaAVA.galRes (jLow.{w, v} e eF hF j) τ))))
  obtain ⟨σ, rfl⟩ := (galE.{w, v} eF).surjective τ
  rw [MulEquiv.symm_apply_apply, galRes_jLow, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_eq,
    ptsE_map.{w, v} e A e hk eF hF _ _ (acE_jLow.{w, v} e eF hF j), MulEquiv.apply_symm_apply]

end Res

end SAVUniv
