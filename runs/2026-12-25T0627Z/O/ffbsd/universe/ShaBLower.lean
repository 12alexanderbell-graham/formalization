import Closure.FFUnivShaLowerB

/-!
# Reader B's Ш injects into Ш of the lowered curve and abelian variety (row O176)

Run 2026-12-25T0627Z, continuation of `FFUniv.ShaLowerB`: `sigmaLow` (the local embeddings moved along `ksEquivU`,
`lxB`), `ptMap_locB`, `cocB`, `isCocycle_cocB`, `locTriv_cocB`, **`shaLowerB`**, **`shaLowerB_injective`**,
**`finite_sha_of_lowerB`**.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry MonObj

namespace FFUniv

variable (D : ReaderFFBSDB.CurveData.{max v w}) (A : ReaderFFBSDB.AbelianVariety D.K)
  (σ : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x)

/-- **The local embeddings of the lowered curve.** -/
noncomputable def sigmaLow (x₀ : (lowerCurve.{w, v} D).Place) :
    ReaderFFBSDB.Ksep (lowerCurve.{w, v} D) →ₐ[(lowerCurve.{w, v} D).K] ReaderFFBSDB.Lx (lowerCurve.{w, v} D) x₀ :=
  { ((lxB.{w, v} D x₀).symm.toRingHom.comp ((σ (placeEquivB.{w, v} D x₀)).toRingHom.comp
      (ksEquivU.{w, v} (ffEquiv.{w, v} D)).toRingHom)) with
    commutes' := fun a => by
      change (lxB.{w, v} D x₀).symm (σ (placeEquivB.{w, v} D x₀) (ksEquivU.{w, v} (ffEquiv.{w, v} D)
        (algebraMap (lowerCurve.{w, v} D).K (ReaderFFBSDA.Ks (lowerCurve.{w, v} D).K) a))) = _
      rw [ksEquivU_alg, AlgHom.commutes, ← lxB_alg, RingEquiv.symm_apply_apply] }

theorem sigmaLow_apply (x₀ : (lowerCurve.{w, v} D).Place) (y : ReaderFFBSDB.Ksep (lowerCurve.{w, v} D)) :
    lxB.{w, v} D x₀ (sigmaLow.{w, v} D σ x₀ y) = σ (placeEquivB.{w, v} D x₀) (ksEquivU.{w, v} (ffEquiv.{w, v} D) y) :=
  RingEquiv.apply_symm_apply _ _

theorem ptMap_locB (x₀ : (lowerCurve.{w, v} D).Place)
    (P : ReaderFFBSDB.AP (lowerAVB.{w, v} D A) (ReaderFFBSDB.Ksep (lowerCurve.{w, v} D))) :
    ReaderFFBSDB.ptMap A (σ (placeEquivB.{w, v} D x₀)) (mksB.{w, v} D A P) =
      locB.{w, v} D A x₀ (ReaderFFBSDB.ptMap (lowerAVB.{w, v} D A) (sigmaLow.{w, v} D σ x₀) P) := by
  apply Additive.toMul.injective
  exact (ptsEquivLower_ptsMap.{w, v} (ffEquiv.{w, v} D) (toA A) (ksEquivU.{w, v} (ffEquiv.{w, v} D)) _ _
    (ksEquivU_comp.{w, v} (ffEquiv.{w, v} D)) (lxB.{w, v} D x₀) _ _ (lxB_comp.{w, v} D x₀)
    (sigmaLow.{w, v} D σ x₀).toRingHom (σ (placeEquivB.{w, v} D x₀)).toRingHom
    (RingHom.ext fun y => (sigmaLow_apply.{w, v} D σ x₀ y).symm)
    (RingHom.ext fun a => (sigmaLow.{w, v} D σ x₀).commutes a)
    (RingHom.ext fun a => (σ (placeEquivB.{w, v} D x₀)).commutes a) (Additive.toMul P)).symm

theorem mksB_galAct (g₀ : ReaderFFBSDB.GK (lowerCurve.{w, v} D))
    (P : ReaderFFBSDB.AP (lowerAVB.{w, v} D A) (ReaderFFBSDB.Ksep (lowerCurve.{w, v} D))) :
    mksB.{w, v} D A (ReaderFFBSDB.galAct (lowerAVB.{w, v} D A) g₀ P) =
      ReaderFFBSDB.galAct A ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀) (mksB.{w, v} D A P) := by
  rw [galAct_mksB, MulEquiv.apply_symm_apply]

/-- A cocycle of `A` gives one of the lowered abelian variety. -/
noncomputable def cocB (f : ReaderFFBSDB.GK D → ReaderFFBSDB.AP A (ReaderFFBSDB.Ksep D)) :
    ReaderFFBSDB.GK (lowerCurve.{w, v} D) →
      ReaderFFBSDB.AP (lowerAVB.{w, v} D A) (ReaderFFBSDB.Ksep (lowerCurve.{w, v} D)) :=
  fun g₀ => (mksB.{w, v} D A).symm (f ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀))

theorem isCocycle_cocB {f : ReaderFFBSDB.GK D → ReaderFFBSDB.AP A (ReaderFFBSDB.Ksep D)}
    (hf : ReaderFFBSDB.IsCocycle A f) : ReaderFFBSDB.IsCocycle (lowerAVB.{w, v} D A) (cocB.{w, v} D A f) := by
  refine ⟨(hf.1.comp_continuous (continuous_galEquivU_symm.{w, v} (ffEquiv.{w, v} D))).comp _, fun g h => ?_⟩
  apply (mksB.{w, v} D A).injective
  simp only [cocB]
  rw [map_add, mksB_galAct, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    map_mul, hf.2]

/-- The compatibility of `sigmaLow` with Galois elements moves to `σ`. -/
theorem sigmaLow_over (x₀ : (lowerCurve.{w, v} D).Place) (h₀ : ReaderFFBSDB.Gx (lowerCurve.{w, v} D) x₀)
    (g₀ : ReaderFFBSDB.GK (lowerCurve.{w, v} D))
    (hO : ∀ y, sigmaLow.{w, v} D σ x₀ (g₀ y) = h₀ (sigmaLow.{w, v} D σ x₀ y)) (y : ReaderFFBSDB.Ksep D) :
    σ (placeEquivB.{w, v} D x₀) ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀ y) =
      (gxB.{w, v} D x₀).symm h₀ (σ (placeEquivB.{w, v} D x₀) y) := by
  obtain ⟨y₀, rfl⟩ := (ksEquivU.{w, v} (ffEquiv.{w, v} D)).surjective y
  have e1 := galEquivU_apply.{w, v} (ffEquiv.{w, v} D) ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀) y₀
  rw [MulEquiv.apply_symm_apply] at e1
  have e2 := galEquivU_apply.{w, v} (kvB.{w, v} D x₀) ((gxB.{w, v} D x₀).symm h₀) (sigmaLow.{w, v} D σ x₀ y₀)
  rw [MulEquiv.apply_symm_apply] at e2
  rw [← e1, ← sigmaLow_apply, hO, ← sigmaLow_apply]
  exact e2

theorem locTriv_cocB {f : ReaderFFBSDB.GK D → ReaderFFBSDB.AP A (ReaderFFBSDB.Ksep D)}
    (hl : ∀ x, ReaderFFBSDB.LocallyTrivial D A σ x f) (x₀ : (lowerCurve.{w, v} D).Place) :
    ReaderFFBSDB.LocallyTrivial (lowerCurve.{w, v} D) (lowerAVB.{w, v} D A) (sigmaLow.{w, v} D σ) x₀
      (cocB.{w, v} D A f) := by
  obtain ⟨m, hm⟩ := hl (placeEquivB.{w, v} D x₀)
  refine ⟨(locB.{w, v} D A x₀).symm m, fun h₀ g₀ hO => ?_⟩
  apply (locB.{w, v} D A x₀).injective
  have hO' := sigmaLow_over.{w, v} D σ x₀ h₀ g₀ hO
  have key := hm ((gxB.{w, v} D x₀).symm h₀) ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀) hO'
  have hg := galAct_locB.{w, v} D A x₀ ((gxB.{w, v} D x₀).symm h₀) ((locB.{w, v} D A x₀).symm m)
  rw [MulEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hg
  have hz : mksB.{w, v} D A (cocB.{w, v} D A f g₀) = f ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀) :=
    AddEquiv.apply_symm_apply _ _
  have hs := map_sub (locB.{w, v} D A x₀) (ReaderFFBSDB.galAct (lowerAVB.{w, v} D A)
    (ReaderFFBSDB.Gx.toAut (lowerCurve.{w, v} D) x₀ h₀) ((locB.{w, v} D A x₀).symm m)) ((locB.{w, v} D A x₀).symm m)
  rw [AddEquiv.apply_symm_apply] at hs
  rw [hs, ← hg, ← key, ← hz, ptMap_locB]

/-- **The map `Sha D A σ → Sha (lowerCurve D) (lowerAVB D A) (sigmaLow D σ)`.** -/
noncomputable def shaLowerB : ReaderFFBSDB.Sha D A σ →
    ReaderFFBSDB.Sha (lowerCurve.{w, v} D) (lowerAVB.{w, v} D A) (sigmaLow.{w, v} D σ) :=
  Quot.lift (fun z => Quot.mk _ ⟨cocB.{w, v} D A z.1, isCocycle_cocB.{w, v} D A z.2.1,
      locTriv_cocB.{w, v} D A σ z.2.2⟩)
    (fun z z' ⟨m, hm⟩ => Quot.sound ⟨(mksB.{w, v} D A).symm m, fun g₀ => by
      apply (mksB.{w, v} D A).injective
      change mksB.{w, v} D A ((mksB.{w, v} D A).symm (z.1 ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀)) -
        (mksB.{w, v} D A).symm (z'.1 ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm g₀))) = _
      rw [map_sub, map_sub, mksB_galAct, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, hm]⟩)

/-- **`shaLowerB` is injective.** -/
theorem shaLowerB_injective : Function.Injective (shaLowerB.{w, v} D A σ) := by
  intro a b
  induction a using Quot.ind with | mk z => ?_
  induction b using Quot.ind with | mk z' => ?_
  intro h
  refine (fun key => ?_) (eqvGen_rel' ?refl ?symm ?trans (Quot.eqvGen_exact h))
  case refl =>
    intro f
    exact ⟨0, fun g => by simp⟩
  case symm =>
    rintro f f' ⟨m, hm⟩
    refine ⟨-m, fun g => ?_⟩
    rw [map_neg, show f'.1 g - f.1 g = -(f.1 g - f'.1 g) by abel, hm g]
    abel
  case trans =>
    rintro f f' f'' ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun g => ?_⟩
    rw [map_add, show f.1 g - f''.1 g = (f.1 g - f'.1 g) + (f'.1 g - f''.1 g) by abel, hm g, hm' g]
    abel
  obtain ⟨m₀, hm₀⟩ := key
  refine Quot.sound ⟨mksB.{w, v} D A m₀, fun g => ?_⟩
  have h1 := hm₀ (galEquivU.{w, v} (ffEquiv.{w, v} D) g)
  change (mksB.{w, v} D A).symm (z.1 ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm
      (galEquivU.{w, v} (ffEquiv.{w, v} D) g))) -
    (mksB.{w, v} D A).symm (z'.1 ((galEquivU.{w, v} (ffEquiv.{w, v} D)).symm
      (galEquivU.{w, v} (ffEquiv.{w, v} D) g))) = _ at h1
  rw [MulEquiv.symm_apply_apply] at h1
  have h2 := congrArg (mksB.{w, v} D A) h1
  rw [map_sub, map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← galAct_mksB] at h2
  exact h2

/-- **Reader B's Ш is finite once that of the lowered curve and abelian variety is.** -/
theorem finite_sha_of_lowerB
    (h : Finite (ReaderFFBSDB.Sha (lowerCurve.{w, v} D) (lowerAVB.{w, v} D A) (sigmaLow.{w, v} D σ))) :
    Finite (ReaderFFBSDB.Sha D A σ) :=
  Finite.of_injective _ (shaLowerB_injective.{w, v} D A σ)

end FFUniv
