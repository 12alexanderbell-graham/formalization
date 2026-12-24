import Closure.FFBSDH1A

/-!
# Reader A's Galois action on `H¹` is reader B's local one, along `h1Loc` (O176, piece (a5))

Run 2026-12-24T2227Z, piece (a5) of `RANK_A_ROUTE.md`, over ANY reader-B curve `D` (setting of `FFBSDShaGen`: `e`,
reader-A places `w x`, completions `c x` with `hc`) and OpenAI's `G` covering `avB e A`:

* `ptsG_gal`, `globTate_gal`: reader A's global Galois action on `A(K^sep)` and `T_ℓ A` is OpenAI's `G.map` of
  `galEquiv e g0` on `G(D.K^sep)` and its Tate module;
* **`h1Glob_gal`**: on `H¹`, `f ∘ galTate g0` corresponds to `(h1Glob f) ∘ Tate.map (gm G (galEquiv e g0))`;
* `sigmaG_rel`: if `τ ∈ Gal(K_v^sep/K_v)` restricts to `σ ∈ G_K` along reader A's local embedding `e'` (`e'.Over σ τ`),
  then reader B's `galvE τ` restricts to `galEquiv e σ` along `sigmaG e'`;
* **`h1Loc_gal`**: then `h1Loc (galH1 σ f) = T.contra (galvE τ) (h1Loc f)` for OpenAI's `TateData` `T` on `L_x`, with
  `h1Loc` along `sigmaG e'`.
-/

noncomputable section

namespace FFBSDGalA

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity OAI.AlgebraicGeometry.FunctionFieldBSD
open ReaderFFBSDB
open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

variable {K : Type} [Field K] (D : CurveData.{0}) (e : D.K ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)
  (G : AGp (AlgebraicGeometry.Sp D.K)) (he : G.over = (FFBSDTransA.avB e A).X)
  (hg : (he ▸ G.overGrp : CategoryTheory.GrpObj (FFBSDTransA.avB e A).X) = (FFBSDTransA.avB e A).grp)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- General (any reader-B abelian variety `AB` covered by `G`, any field `L` over `D.K`): OpenAI's `ptEquiv` carries
reader B's Galois action to `gm G`. Stated over a VARIABLE `AB`, so the kernel never unfolds `avB` (PROMPT kernel
note, remedy (1)). -/
theorem ptEquiv_symm_galAct (AB : ReaderFFBSDB.AbelianVariety D.K) (he' : G.over = AB.X)
    (hg' : (he' ▸ G.overGrp : CategoryTheory.GrpObj AB.X) = AB.grp) {L : Type} [Field L] [Algebra D.K L]
    (g : L ≃ₐ[D.K] L) (Q : ReaderFFBSDB.AP AB L) :
    (FFBSDPtEquiv.ptEquiv G AB he' hg' L).symm (ReaderFFBSDB.galAct AB g Q) =
      FFBSDTateChange.gm G (g : L →ₐ[D.K] L) ((FFBSDPtEquiv.ptEquiv G AB he' hg' L).symm Q) := by
  apply (FFBSDPtEquiv.ptEquiv G AB he' hg' L).injective
  rw [AddEquiv.apply_symm_apply, FFBSDTateChange.gm, FFBSDPtEquiv.ptEquiv_map, AddEquiv.apply_symm_apply]
  rfl

/-- Reader A's global Galois action on points is OpenAI's `G.map` along `galEquiv e g0`. -/
theorem ptsG_gal (g0 : ReaderFFBSDA.GalK K) (P : ReaderFFBSDA.MKs A) :
    FFBSDH1A.ptsG D e A G he hg (ReaderFFBSDA.galPts A g0 P) =
      FFBSDTateChange.gm G (FFBSDTransA.galEquiv e g0 : SeparableClosure D.K →ₐ[D.K] SeparableClosure D.K)
        (FFBSDH1A.ptsG D e A G he hg P) := by
  unfold FFBSDH1A.ptsG
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, FFBSDTransA.globalEquiv_gal]
  exact ptEquiv_symm_galAct D G (FFBSDTransA.avB e A) he hg (FFBSDTransA.galEquiv e g0) _

/-- Reader A's global Galois action on `T_ℓ A` is OpenAI's induced map on `T_ℓ G(D.K^sep)`. -/
theorem globTate_gal (g0 : ReaderFFBSDA.GalK K) (t : ReaderFFBSDA.Tate ℓ A) :
    FFBSDH1A.globTate D e A G he hg ℓ (ReaderFFBSDA.galTate ℓ A g0 t) =
      TateModule.induced ℓ
        (FFBSDTateChange.gm G (FFBSDTransA.galEquiv e g0 : SeparableClosure D.K →ₐ[D.K] SeparableClosure D.K))
        (FFBSDH1A.globTate D e A G he hg ℓ t) :=
  TateModule.ext fun n => by
    rw [TateModule.induced_ev, FFBSDH1A.globTate_ev, FFBSDH1A.globTate_ev, ← ptsG_gal]
    rfl

/-- **Reader A's contragredient action, read on OpenAI's `V_ℓ G(D.K^sep)`.** -/
theorem h1Glob_gal (g0 : ReaderFFBSDA.GalK K) (f : ReaderFFBSDA.H1 ℓ A) :
    FFBSDH1A.h1Glob D e A G he hg ℓ (f ∘ₗ ReaderFFBSDA.galTate ℓ A g0) =
      (FFBSDH1A.h1Glob D e A G he hg ℓ f) ∘ₗ
        Tate.map ℓ (FFBSDTateChange.gm G
          (FFBSDTransA.galEquiv e g0 : SeparableClosure D.K →ₐ[D.K] SeparableClosure D.K)) := by
  refine (LinearMap.liftBaseChangeEquiv ℚ_[ℓ]).symm.injective (LinearMap.ext fun t => ?_)
  rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply]
  have h1 : ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t : Tate.V _ ℓ) = (Tate.tower _ ℓ).toRat t := rfl
  rw [h1, Tate.map_toRat, FFBSDH1A.h1Glob, FFBSDH1A.dualEquiv_toRat, FFBSDH1A.dualEquiv_toRat,
    LinearMap.comp_apply, Tate.limEquiv_towerMap]
  congr 1
  apply (FFBSDH1A.globTate D e A G he hg ℓ).injective
  rw [globTate_gal, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (w : D.Place → ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
  (hc : ∀ x (a : K), c x ((w x).toKv a) = algebraMap D.K (D.Kv x) (e.symm a))

/-- **Restriction along reader A's local embedding becomes restriction along `sigmaG`.** -/
theorem sigmaG_rel (x : D.Place) (e' : ReaderFFBSDA.LocalEmb (w x)) (σ : ReaderFFBSDA.GalK K) (τ : (w x).Galv)
    (hσ : e'.Over σ τ) (y : SeparableClosure D.K) :
    (Gx.toAut D x (FFBSDShaGen.galvE D w c x τ)) (FFBSDShaGen.sigmaG D e w c hc x e' y) =
      FFBSDShaGen.sigmaG D e w c hc x e' (FFBSDTransA.galEquiv e σ y) := by
  letI := FFBSDTransA.algKs e
  obtain ⟨y0, rfl⟩ := (FFBSDTransA.ksEquiv e).surjective y
  rw [FFBSDTransA.galEquiv_apply, FFBSDShaGen.sigmaG_ks, FFBSDShaGen.sigmaG_ks, hσ y0]
  exact FFBSDShaGen.galvE_apply D w c x τ (e'.emb y0)

theorem over_inv {x : D.Place} (e' : ReaderFFBSDA.LocalEmb (w x)) {σ : ReaderFFBSDA.GalK K} {τ : (w x).Galv}
    (hσ : e'.Over σ τ) : e'.Over σ⁻¹ τ⁻¹ := by
  intro y
  have h := hσ (σ⁻¹ y)
  rw [show σ (σ⁻¹ y) = y from σ.apply_symm_apply y] at h
  rw [h]
  exact (τ.symm_apply_apply _).symm

/-- **Reader A's contragredient Galois action on `H¹` is reader B's local one, along `h1Loc`.** -/
theorem h1Loc_gal (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (x : D.Place) (e' : ReaderFFBSDA.LocalEmb (w x))
    (σ : ReaderFFBSDA.GalK K) (τ : (w x).Galv) (hσ : e'.Over σ τ) (f : ReaderFFBSDA.H1 ℓ A) :
    FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x e') (ReaderFFBSDA.galH1 ℓ A σ f) =
      (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).contra
        (FFBSDShaGen.galvE D w c x τ)
        (FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x e') f) := by
  set i := FFBSDShaGen.sigmaG D e w c hc x e'
  set T := FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)
  refine LinearMap.ext fun (v : Tate.V (G.pt (FFBSDPtEquiv.sL (Lx D x))) ℓ) => ?_
  change FFBSDH1A.h1Glob D e A G he hg ℓ (f ∘ₗ ReaderFFBSDA.galTate ℓ A σ⁻¹)
      ((FFBSDTateChange.changeEquiv G ℓ a hℓ i).symm v) =
    FFBSDH1A.h1Glob D e A G he hg ℓ f
      ((FFBSDTateChange.changeEquiv G ℓ a hℓ i).symm ((T.ρ (FFBSDShaGen.galvE D w c x τ))⁻¹ v))
  rw [h1Glob_gal, LinearMap.comp_apply]
  congr 1
  rw [← map_inv]
  refine (LinearEquiv.eq_symm_apply _).mpr ?_
  have hrel := sigmaG_rel D e w c hc x e' σ⁻¹ τ⁻¹ (over_inv D w e' hσ)
  rw [map_inv] at hrel
  have h := FFBSDTateChange.tate_intertwine G ℓ i (FFBSDTransA.galEquiv e σ⁻¹)
    (Gx.toAut D x (FFBSDShaGen.galvE D w c x τ)⁻¹) hrel ((FFBSDTateChange.changeEquiv G ℓ a hℓ i).symm v)
  rw [FFBSDTateChange.changeEquiv_apply, ← h, ← FFBSDTateChange.changeEquiv_apply G ℓ a hℓ i,
    LinearEquiv.apply_symm_apply]
  rfl

end FFBSDGalA
