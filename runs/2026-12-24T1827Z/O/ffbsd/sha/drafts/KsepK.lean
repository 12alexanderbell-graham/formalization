/-! DRAFT (run 2026-12-24T1827Z, last 10 minutes), NOT in the manifest: the retyping of STATE next step 2 (`ksK`, `galK`, `phiK`, `globalK`, `globalK_gal`, every type written `ReaderFFBSDB.Ksep D`, over a variable curve, proofs copied from `FFBSDTransA`). Its one compile was killed for memory (exit 137); NOT bisected: which declaration, and whether elaborator or kernel, is unknown. -/
import Closure.FFBSDShaGen

namespace FFBSDShaK

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

universe u

variable {K : Type u} [Field K] (D : ReaderFFBSDB.CurveData.{u}) (e : D.K ≃+* K)

noncomputable def ksK : letI := FFBSDTransA.algKs e; ReaderFFBSDA.Ks K ≃ₐ[D.K] ReaderFFBSDB.Ksep D :=
  letI := FFBSDTransA.algKs e
  haveI := FFBSDTransA.isSepClosure_Ks e
  IsSepClosure.equiv D.K (ReaderFFBSDA.Ks K) (ReaderFFBSDB.Ksep D)

theorem ksK_alg (a : K) :
    ksK D e (algebraMap K (ReaderFFBSDA.Ks K) a) = algebraMap D.K (ReaderFFBSDB.Ksep D) (e.symm a) := by
  letI := FFBSDTransA.algKs e
  have h : algebraMap K (ReaderFFBSDA.Ks K) a = algebraMap D.K (ReaderFFBSDA.Ks K) (e.symm a) := by
    simp [RingHom.algebraMap_toAlgebra]
  rw [h, AlgEquiv.commutes]

noncomputable def galK : ReaderFFBSDA.GalK K ≃* ReaderFFBSDB.GK D where
  toFun σ := letI := FFBSDTransA.algKs e; (ksK D e).symm.trans ((FFBSDTransA.galL e σ).trans (ksK D e))
  invFun τ := letI := FFBSDTransA.algKs e
    { ((ksK D e).trans (τ.trans (ksK D e).symm)).toRingEquiv with
      commutes' := fun a => by
        change (ksK D e).symm (τ (ksK D e (algebraMap K (ReaderFFBSDA.Ks K) a))) = _
        rw [ksK_alg, AlgEquiv.commutes, ← ksK_alg, AlgEquiv.symm_apply_apply] }
  left_inv σ := by ext x; simp [FFBSDTransA.galL]
  right_inv τ := by ext x; simp [FFBSDTransA.galL]
  map_mul' σ τ := by ext x; simp [FFBSDTransA.galL]

theorem galK_apply (σ : ReaderFFBSDA.GalK K) (x : ReaderFFBSDA.Ks K) :
    galK D e σ (ksK D e x) = ksK D e (σ x) := by
  simp [galK, FFBSDTransA.galL]

noncomputable abbrev phiK : K →+* ReaderFFBSDB.Ksep D :=
  letI := FFBSDTransA.algKs e
  (ksK D e).toRingEquiv.toRingHom.comp (algebraMap K (ReaderFFBSDA.Ks K))

theorem phiK_comp : (phiK D e).comp e.toRingHom = algebraMap D.K (ReaderFFBSDB.Ksep D) := by
  ext a
  have := ksK_alg D e (e a)
  rw [RingEquiv.symm_apply_apply] at this
  exact congrArg Subtype.val this

noncomputable def globalK (A : ReaderFFBSDA.AbelianVariety K) :
    ReaderFFBSDA.MKs A ≃+ ReaderFFBSDB.AP (FFBSDTransA.avB e A) (ReaderFFBSDB.Ksep D) :=
  letI := FFBSDTransA.algKs e
  (FFBSDTransA.pushEquiv A (algebraMap K (ReaderFFBSDA.Ks K)) (phiK D e) (ksK D e).toRingEquiv rfl).trans
    (FFBSDTransA.ptsEquiv e A (phiK D e) (phiK_comp D e))

theorem globalK_apply (A : ReaderFFBSDA.AbelianVariety K) (P : ReaderFFBSDA.MKs A) :
    letI := FFBSDTransA.algKs e
    globalK D e A P = FFBSDTransA.ptsEquiv e A (phiK D e) (phiK_comp D e)
      (ReaderFFBSDA.push A (algebraMap K (ReaderFFBSDA.Ks K)) (phiK D e) (ksK D e).toRingEquiv.toRingHom rfl P) :=
  rfl

theorem globalK_gal (A : ReaderFFBSDA.AbelianVariety K) (σ : ReaderFFBSDA.GalK K) (P : ReaderFFBSDA.MKs A) :
    globalK D e A (ReaderFFBSDA.galPts A σ P) =
      ReaderFFBSDB.galAct (FFBSDTransA.avB e A) (galK D e σ) (globalK D e A P) := by
  letI := FFBSDTransA.algKs e
  have hσ : ((galK D e σ).toAlgHom.toRingHom).comp (phiK D e) = phiK D e := by
    ext a
    refine congrArg Subtype.val ?_
    change galK D e σ (ksK D e (algebraMap K _ a)) = ksK D e (algebraMap K _ a)
    rw [galK_apply, σ.commutes]
  rw [globalK_apply, globalK_apply, FFBSDTransA.galPts_eq, show ReaderFFBSDB.galAct (FFBSDTransA.avB e A) (galK D e σ) _ = ReaderFFBSDB.ptMap (FFBSDTransA.avB e A) (galK D e σ).toAlgHom _ from rfl,
    ← FFBSDTransA.ptsEquiv_push e A (phiK D e) (phiK D e) (phiK_comp D e) (phiK_comp D e) (galK D e σ).toAlgHom hσ,
    FFBSDTransA.push_comp, FFBSDTransA.push_comp]
  congr 1
  refine FFBSDTransA.push_congr A _ _ _ _ ?_ _ _ P
  ext x
  exact congrArg Subtype.val (galK_apply D e σ x).symm

end FFBSDShaK
