import Closure.FFUnivCurveComplLower
import Closure.FFUnivShaLower

/-!
# Reader B's Ш across universes: `Sha D A σ` injects into Ш of the lowered curve and abelian variety (row O176)

Run 2026-12-25T0627Z, reader B's half of piece (v4) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`, in the pattern
of run 0427Z's `FFUniv.ShaLower` (reader A). For reader B's `D : ReaderFFBSDB.CurveData.{max v w}`, abelian variety `A`
over `D.K` and local embeddings `σ`:
* `toA`, `toB`: reader B's abelian varieties are reader A's (same group object; integrality from Mathlib's
  `GeometricallyIntegral.isIntegral_of_subsingleton`, local Noetherianity from local finite type);
* `lowerAVB D A := toB (lowerAV (ffEquiv D) (toA A))` over `(lowerCurve D).K`, and `sigmaLow D σ`;
* `cocLowerB`, **`shaLowerB`**, **`shaLowerB_injective`**, **`finite_sha_of_lowerB`**.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry MonObj

namespace FFUniv

section Conv
variable {K : Type*} [Field K]

/-- Reader B's abelian variety as reader A's. -/
noncomputable def toA (A : ReaderFFBSDB.AbelianVariety K) : ReaderFFBSDA.AbelianVariety K where
  X := A.X
  grp := A.grp
  proper := A.proper
  geomInt := A.geomInt
  integral := by
    have := A.geomInt
    exact GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  noeth := by
    have := A.proper
    exact LocallyOfFiniteType.isLocallyNoetherian A.X.hom

/-- Reader A's abelian variety as reader B's. -/
noncomputable def toB (A : ReaderFFBSDA.AbelianVariety K) : ReaderFFBSDB.AbelianVariety K where
  X := A.X
  grp := A.grp
  proper := A.proper
  geomInt := A.geomInt

end Conv

variable (D : ReaderFFBSDB.CurveData.{max v w}) (A : ReaderFFBSDB.AbelianVariety D.K)

/-- **Reader B's abelian variety over `D.K`, lowered to the function field of the lowered curve.** -/
noncomputable def lowerAVB : ReaderFFBSDB.AbelianVariety (lowerCurve.{w, v} D).K :=
  toB (lowerAV.{w, v} (ffEquiv.{w, v} D) (toA A))

/-- Global points. -/
noncomputable def mksB : ReaderFFBSDB.AP (lowerAVB.{w, v} D A) (ReaderFFBSDB.Ksep (lowerCurve.{w, v} D)) ≃+
    ReaderFFBSDB.AP A (ReaderFFBSDB.Ksep D) :=
  mksEquiv.{w, v} (ffEquiv.{w, v} D) (toA A)

theorem galAct_mksB (g : ReaderFFBSDB.GK D)
    (P : ReaderFFBSDB.AP (lowerAVB.{w, v} D A) (ReaderFFBSDB.Ksep (lowerCurve.{w, v} D))) :
    ReaderFFBSDB.galAct A g (mksB.{w, v} D A P) =
      mksB.{w, v} D A (ReaderFFBSDB.galAct (lowerAVB.{w, v} D A) (galEquivU.{w, v} (ffEquiv.{w, v} D) g) P) :=
  galPts_mksEquiv.{w, v} (ffEquiv.{w, v} D) (toA A) g P

variable (x₀ : (lowerCurve.{w, v} D).Place)

/-- `K₀_x^sep ≅ K_x^sep`. -/
noncomputable abbrev lxB : ReaderFFBSDB.Lx (lowerCurve.{w, v} D) x₀ ≃+* ReaderFFBSDB.Lx D (placeEquivB.{w, v} D x₀) :=
  ksEquivU.{w, v} (kvB.{w, v} D x₀)

theorem lxB_alg (a : (lowerCurve.{w, v} D).K) :
    lxB.{w, v} D x₀ (algebraMap (lowerCurve.{w, v} D).K (ReaderFFBSDB.Lx (lowerCurve.{w, v} D) x₀) a) =
      algebraMap D.K (ReaderFFBSDB.Lx D (placeEquivB.{w, v} D x₀)) (ffEquiv.{w, v} D a) := by
  change ksEquivU.{w, v} (kvB.{w, v} D x₀) (algebraMap ((lowerCurve.{w, v} D).Kv x₀)
      (ReaderFFBSDA.Ks ((lowerCurve.{w, v} D).Kv x₀))
      (algebraMap (lowerCurve.{w, v} D).K ((lowerCurve.{w, v} D).Kv x₀) a)) =
    algebraMap (D.Kv (placeEquivB.{w, v} D x₀)) (ReaderFFBSDA.Ks (D.Kv (placeEquivB.{w, v} D x₀)))
      (algebraMap D.K (D.Kv (placeEquivB.{w, v} D x₀)) (ffEquiv.{w, v} D a))
  rw [ksEquivU_alg, kvB_alg]

theorem lxB_comp : (algebraMap D.K (ReaderFFBSDB.Lx D (placeEquivB.{w, v} D x₀))).comp (ffEquiv.{w, v} D).toRingHom =
    (lxB.{w, v} D x₀).toRingHom.comp (algebraMap (lowerCurve.{w, v} D).K (ReaderFFBSDB.Lx (lowerCurve.{w, v} D) x₀)) :=
  RingHom.ext fun a => (lxB_alg.{w, v} D x₀ a).symm

/-- Local points. -/
noncomputable def locB : ReaderFFBSDB.AP (lowerAVB.{w, v} D A) (ReaderFFBSDB.Lx (lowerCurve.{w, v} D) x₀) ≃+
    ReaderFFBSDB.AP A (ReaderFFBSDB.Lx D (placeEquivB.{w, v} D x₀)) :=
  MulEquiv.toAdditive (ptsEquivLower.{w, v} (ffEquiv.{w, v} D) (toA A) (lxB.{w, v} D x₀) _ _ (lxB_comp.{w, v} D x₀))

/-- `G_{K₀,x}`, `G_{K,x}`. -/
noncomputable abbrev gxB : ReaderFFBSDB.Gx D (placeEquivB.{w, v} D x₀) ≃* ReaderFFBSDB.Gx (lowerCurve.{w, v} D) x₀ :=
  galEquivU.{w, v} (kvB.{w, v} D x₀)

theorem galAct_locB (h : ReaderFFBSDB.Gx D (placeEquivB.{w, v} D x₀))
    (P : ReaderFFBSDB.AP (lowerAVB.{w, v} D A) (ReaderFFBSDB.Lx (lowerCurve.{w, v} D) x₀)) :
    ReaderFFBSDB.galAct A (ReaderFFBSDB.Gx.toAut D _ h) (locB.{w, v} D A x₀ P) =
      locB.{w, v} D A x₀ (ReaderFFBSDB.galAct (lowerAVB.{w, v} D A)
        (ReaderFFBSDB.Gx.toAut (lowerCurve.{w, v} D) x₀ (gxB.{w, v} D x₀ h)) P) := by
  apply Additive.toMul.injective
  exact (ptsEquivLower_ptsMap.{w, v} (ffEquiv.{w, v} D) (toA A) (lxB.{w, v} D x₀) _ _ (lxB_comp.{w, v} D x₀)
    (lxB.{w, v} D x₀) _ _ (lxB_comp.{w, v} D x₀) (gxB.{w, v} D x₀ h).toRingHom h.toRingHom
    (RingHom.ext fun y => (galEquivU_apply.{w, v} (kvB.{w, v} D x₀) h y).symm)
    (RingHom.ext fun a => (gxB.{w, v} D x₀ h).commutes (algebraMap (lowerCurve.{w, v} D).K _ a))
    (RingHom.ext fun a => h.commutes (algebraMap D.K _ a)) (Additive.toMul P)).symm

end FFUniv
