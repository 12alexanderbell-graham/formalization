import Closure.FFBSDCurveDataA
import Closure.FFCurveModelPlaces
import Closure.FFCurveValMap
import Closure.FFBSDTransA

/-!
# Reader A's completions of a global function field are reader B's completions of the model (row O176)

Run 2026-12-24T1627Z, first half of piece (t2) of `runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`: for a global function
field `K` with constant field `k` (reader A's hypotheses), the model `B := modelBase t ht hconst` of run 1427Z and
reader B's curve `D := curveData B`, every place `x` of `D` gives reader A's place **`placeOfX x`** of `K` (all of them:
**`placeEquivK`**), and reader A's completion of `K` there is reader B's completion `D.Kv x` (**`complK`**), compatibly
with `modelK` (**`complK_toKv`**), by `FFCurveFin.completionEquiv` and `FFBSDCurveA.complA`; the separable closures
and local Galois groups follow by `FFBSDTransA.ksEquiv`, `galEquiv` (**`kvsEquiv`**, **`galvEquiv`**).
-/

namespace FFBSDLocalA

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD FFCurveFin FFBSDCurveA IntermediateField
open scoped WithZero

variable {k : Type} [Field k] [Finite k] {K : Type} [Field K] [Algebra k K] (t : K) (ht : Transcendental k t)
  [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
  (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range)

/-- Reader A's place of `K` at a place `x` of reader B's model curve. -/
noncomputable def placeOfX (x : (curveData (modelBase t ht hconst)).Place) : ReaderFFBSDA.Place K :=
  (modelPlaces t ht hconst).symm (placesB _ x)

/-- **Reader A's places of `K` are reader B's places of the model curve.** -/
noncomputable def placeEquivK : (curveData (modelBase t ht hconst)).Place ≃ ReaderFFBSDA.Place K :=
  (placesB _).trans (modelPlaces t ht hconst).symm

theorem placeEquivK_apply (x : (curveData (modelBase t ht hconst)).Place) :
    placeEquivK t ht hconst x = placeOfX t ht hconst x := rfl

theorem placeOfX_val (x : (curveData (modelBase t ht hconst)).Place) (a : K) :
    vval (modelBase t ht hconst) (placesB _ x) ((modelKB t ht hconst).symm a) = (placeOfX t ht hconst x).1 a := by
  have h := modelPlaces_vval t ht hconst (placeOfX t ht hconst x) a
  rwa [placeOfX, Equiv.apply_symm_apply] at h

/-- **Reader A's completion of `K` at `placeOfX x` is reader B's completion `Kv x` of the model.** -/
noncomputable def complK (x : (curveData (modelBase t ht hconst)).Place) :
    (placeOfX t ht hconst x).Kv ≃+* (curveData (modelBase t ht hconst)).Kv x :=
  (completionEquiv (placeOfX t ht hconst x).1 (vval (modelBase t ht hconst) (placesB _ x))
    (modelKB t ht hconst).symm (placeOfX_val t ht hconst x)).trans (complA _ x)

/-- `complK` extends `modelK⁻¹`. -/
theorem complK_toKv (x : (curveData (modelBase t ht hconst)).Place) (a : K) :
    complK t ht hconst x ((placeOfX t ht hconst x).toKv a) =
      algebraMap (curveData (modelBase t ht hconst)).K ((curveData (modelBase t ht hconst)).Kv x)
        ((modelKB t ht hconst).symm a) := by
  have h := completionEquiv_coe (placeOfX t ht hconst x).1 (vval (modelBase t ht hconst) (placesB _ x))
    (modelKB t ht hconst).symm (placeOfX_val t ht hconst x) a
  exact (congrArg (complA _ x) h).trans (complA_toKv _ x _)

/-- **Reader A's `K_v^sep` is reader B's `Lx D x`** (over `complK`). -/
noncomputable def kvsEquiv (x : (curveData (modelBase t ht hconst)).Place) :
    letI := FFBSDTransA.algKs (complK t ht hconst x).symm
    (placeOfX t ht hconst x).Kvs ≃ₐ[(curveData (modelBase t ht hconst)).Kv x] ReaderFFBSDB.Lx _ x :=
  FFBSDTransA.ksEquiv (complK t ht hconst x).symm

/-- **Reader A's `Gal(K_v^sep/K_v)` is reader B's `Gx D x`.** -/
noncomputable def galvEquiv (x : (curveData (modelBase t ht hconst)).Place) :
    (placeOfX t ht hconst x).Galv ≃* ReaderFFBSDB.Gx _ x :=
  FFBSDTransA.galEquiv (complK t ht hconst x).symm

theorem galvEquiv_apply (x : (curveData (modelBase t ht hconst)).Place) (τ : (placeOfX t ht hconst x).Galv)
    (y : (placeOfX t ht hconst x).Kvs) :
    galvEquiv t ht hconst x τ (kvsEquiv t ht hconst x y) = kvsEquiv t ht hconst x (τ y) :=
  FFBSDTransA.galEquiv_apply _ τ y

/-! ### Local points -/

open Limits MonObj CartesianMonoidalCategory MonoidalCategory

/-- `modelK` with source reader B's function field of the model curve. -/
noncomputable abbrev eD : (curveData (modelBase t ht hconst)).K ≃+* K := modelKB t ht hconst

/-- `K → L_x^sep` through reader A's `K_v^sep` and `kvsEquiv`. -/
noncomputable abbrev phiL (x : (curveData (modelBase t ht hconst)).Place) :
    K →+* ReaderFFBSDB.Lx (curveData (modelBase t ht hconst)) x :=
  letI := FFBSDTransA.algKs (complK t ht hconst x).symm
  (kvsEquiv t ht hconst x).toRingEquiv.toRingHom.comp (placeOfX t ht hconst x).toKvs

theorem kvsEquiv_alg (x : (curveData (modelBase t ht hconst)).Place) (z : (placeOfX t ht hconst x).Kv) :
    kvsEquiv t ht hconst x (algebraMap (placeOfX t ht hconst x).Kv (placeOfX t ht hconst x).Kvs z) =
      algebraMap ((curveData (modelBase t ht hconst)).Kv x) (ReaderFFBSDB.Lx _ x) (complK t ht hconst x z) := by
  have h := FFBSDTransA.ksEquiv_alg (complK t ht hconst x).symm z
  rwa [RingEquiv.symm_symm] at h

theorem phiL_comp (x : (curveData (modelBase t ht hconst)).Place) :
    (phiL t ht hconst x).comp (eD t ht hconst).toRingHom =
      algebraMap (curveData (modelBase t ht hconst)).K (ReaderFFBSDB.Lx _ x) := by
  ext b
  refine congrArg Subtype.val ?_
  change kvsEquiv t ht hconst x (algebraMap _ _ ((placeOfX t ht hconst x).toKv (eD t ht hconst b))) = _
  rw [kvsEquiv_alg, complK_toKv]
  exact congrArg (fun c : (curveData (modelBase t ht hconst)).K =>
    algebraMap ((curveData (modelBase t ht hconst)).Kv x) (ReaderFFBSDB.Lx _ x)
      (algebraMap (curveData (modelBase t ht hconst)).K _ c)) ((modelKB t ht hconst).symm_apply_apply b)

/-- **Reader A's `A(K_v^sep)` is reader B's `(avB e A)(L_x^sep)`.** -/
noncomputable def localEquiv (A : ReaderFFBSDA.AbelianVariety K) (x : (curveData (modelBase t ht hconst)).Place) :
    ReaderFFBSDA.PtsAdd A (placeOfX t ht hconst x).toKvs ≃+
      ReaderFFBSDB.AP (FFBSDTransA.avB (eD t ht hconst) A) (ReaderFFBSDB.Lx _ x) :=
  letI := FFBSDTransA.algKs (complK t ht hconst x).symm
  (FFBSDTransA.pushEquiv A (placeOfX t ht hconst x).toKvs (phiL t ht hconst x) (kvsEquiv t ht hconst x).toRingEquiv
    rfl).trans (FFBSDTransA.ptsEquiv (eD t ht hconst) A (phiL t ht hconst x) (phiL_comp t ht hconst x))

theorem localEquiv_apply (A : ReaderFFBSDA.AbelianVariety K) (x : (curveData (modelBase t ht hconst)).Place)
    (P : ReaderFFBSDA.PtsAdd A (placeOfX t ht hconst x).toKvs) :
    letI := FFBSDTransA.algKs (complK t ht hconst x).symm
    localEquiv t ht hconst A x P = FFBSDTransA.ptsEquiv (eD t ht hconst) A (phiL t ht hconst x)
      (phiL_comp t ht hconst x) (ReaderFFBSDA.push A (placeOfX t ht hconst x).toKvs (phiL t ht hconst x)
        (kvsEquiv t ht hconst x).toRingEquiv.toRingHom rfl P) :=
  rfl

theorem galLoc_eq (A : ReaderFFBSDA.AbelianVariety K) (v : ReaderFFBSDA.Place K) (τ : v.Galv)
    (P : ReaderFFBSDA.PtsAdd A v.toKvs) :
    ReaderFFBSDA.galLoc A v τ P = ReaderFFBSDA.push A _ _ τ.toRingHom
      (RingHom.ext fun y => by simp [ReaderFFBSDA.Place.toKvs]) P := rfl

theorem galActL_eq (A : ReaderFFBSDB.AbelianVariety (curveData (modelBase t ht hconst)).K)
    (x : (curveData (modelBase t ht hconst)).Place)
    (g : ReaderFFBSDB.Lx _ x ≃ₐ[(curveData (modelBase t ht hconst)).K] ReaderFFBSDB.Lx _ x)
    (Q : ReaderFFBSDB.AP A (ReaderFFBSDB.Lx _ x)) : ReaderFFBSDB.galAct A g Q = ReaderFFBSDB.ptMap A g.toAlgHom Q :=
  rfl

/-- **The local Galois actions agree**: `localEquiv (τ • P) = galvEquiv τ • localEquiv P`. -/
theorem localEquiv_gal (A : ReaderFFBSDA.AbelianVariety K) (x : (curveData (modelBase t ht hconst)).Place)
    (τ : (placeOfX t ht hconst x).Galv) (P : ReaderFFBSDA.PtsAdd A (placeOfX t ht hconst x).toKvs) :
    localEquiv t ht hconst A x (ReaderFFBSDA.galLoc A (placeOfX t ht hconst x) τ P) =
      ReaderFFBSDB.galAct (FFBSDTransA.avB (eD t ht hconst) A)
        (ReaderFFBSDB.Gx.toAut _ x (galvEquiv t ht hconst x τ)) (localEquiv t ht hconst A x P) := by
  letI := FFBSDTransA.algKs (complK t ht hconst x).symm
  have hτ : ((ReaderFFBSDB.Gx.toAut _ x (galvEquiv t ht hconst x τ)).toAlgHom.toRingHom).comp
      (phiL t ht hconst x) = phiL t ht hconst x := by
    ext a
    refine congrArg Subtype.val ?_
    change galvEquiv t ht hconst x τ (kvsEquiv t ht hconst x ((placeOfX t ht hconst x).toKvs a)) =
      kvsEquiv t ht hconst x ((placeOfX t ht hconst x).toKvs a)
    rw [galvEquiv_apply]
    exact congrArg (kvsEquiv t ht hconst x) (τ.commutes _)
  rw [localEquiv_apply, localEquiv_apply, galLoc_eq, galActL_eq,
    ← FFBSDTransA.ptsEquiv_push (eD t ht hconst) A (phiL t ht hconst x) (phiL t ht hconst x)
      (phiL_comp t ht hconst x) (phiL_comp t ht hconst x) _ hτ,
    FFBSDTransA.push_comp, FFBSDTransA.push_comp]
  congr 1
  refine FFBSDTransA.push_congr A _ _ _ _ ?_ _ _ P
  ext y
  exact congrArg Subtype.val (galvEquiv_apply t ht hconst x τ y).symm

/-! ### Local embeddings -/

/-- **Reader B's local embedding from one of reader A's**: `L^sep ≅ K^sep → K_v^sep ≅ L_x^sep`. -/
noncomputable def sigmaOf (x : (curveData (modelBase t ht hconst)).Place)
    (e' : ReaderFFBSDA.LocalEmb (placeOfX t ht hconst x)) :
    ReaderFFBSDB.Ksep (curveData (modelBase t ht hconst)) →ₐ[(curveData (modelBase t ht hconst)).K]
      ReaderFFBSDB.Lx _ x :=
  letI := FFBSDTransA.algKs (eD t ht hconst)
  letI := FFBSDTransA.algKs (complK t ht hconst x).symm
  { toRingHom := (kvsEquiv t ht hconst x).toRingEquiv.toRingHom.comp
      (e'.emb.comp (FFBSDTransA.ksEquiv (eD t ht hconst)).symm.toRingEquiv.toRingHom)
    commutes' := fun b => by
      have h1 : (FFBSDTransA.ksEquiv (eD t ht hconst)).symm
          (algebraMap (curveData (modelBase t ht hconst)).K (SeparableClosure _) b) =
          algebraMap K (ReaderFFBSDA.Ks K) (eD t ht hconst b) :=
        (FFBSDTransA.ksEquiv (eD t ht hconst)).symm.commutes b
      have h2 := congrArg (fun f => f b) (phiL_comp t ht hconst x)
      simp only [RingHom.comp_apply] at h2
      change kvsEquiv t ht hconst x (e'.emb ((FFBSDTransA.ksEquiv (eD t ht hconst)).symm
        (algebraMap _ (SeparableClosure _) b))) = _
      rw [h1]
      have h3 := congrArg (fun f => f (eD t ht hconst b)) e'.hemb
      simp only [RingHom.comp_apply] at h3
      rw [h3]
      exact h2 }

theorem sigmaOf_ks (x : (curveData (modelBase t ht hconst)).Place)
    (e' : ReaderFFBSDA.LocalEmb (placeOfX t ht hconst x)) (y : ReaderFFBSDA.Ks K) :
    letI := FFBSDTransA.algKs (eD t ht hconst)
    sigmaOf t ht hconst x e' (FFBSDTransA.ksEquiv (eD t ht hconst) y) = kvsEquiv t ht hconst x (e'.emb y) := by
  letI := FFBSDTransA.algKs (eD t ht hconst)
  change kvsEquiv t ht hconst x (e'.emb ((FFBSDTransA.ksEquiv (eD t ht hconst)).symm
    (FFBSDTransA.ksEquiv (eD t ht hconst) y))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem locPush_eq (A : ReaderFFBSDA.AbelianVariety K) {v : ReaderFFBSDA.Place K} (e' : ReaderFFBSDA.LocalEmb v)
    (P : ReaderFFBSDA.MKs A) : ReaderFFBSDA.locPush A e' P = ReaderFFBSDA.push A _ _ e'.emb e'.hemb P := rfl

end FFBSDLocalA
