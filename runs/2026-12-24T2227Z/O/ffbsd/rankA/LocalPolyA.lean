import Closure.FFBSDInvA

/-!
# Reader A's local polynomial over `ℚ_ℓ` is reader B's (O176, piece (a7), local part)

Run 2026-12-24T2227Z. Over any reader-B curve (setting of `FFBSDShaGen`, with `hv` of `FFBSDResidueA`), for a local
choice `cA` of reader A at `w x` (embedding and global Frobenius `cA.frob`) and a local `τF` with
`cA.Over cA.frob τF` (one exists by `cA.hfrob`): **`localPolyQl_eq`**: reader A's `localPolyQl ℓ A cA` (the reversed
characteristic polynomial of `Fr` on `H¹^{I}`, global `H¹`) equals reader B's `T.localPoly (IsInertia D x) (galvE τF)`
for OpenAI's `TateData` `T` on `L_x`. Through `h1Loc` along `sigmaG`: invariants by `FFBSDInvA.inertiaInv_iff`,
the Frobenius by `FFBSDGalA.h1Loc_gal`, finite dimension by `FFBSDH1A.finiteDimensional_h1`.
-/

noncomputable section

namespace FFBSDLocalPolyA

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity OAI.AlgebraicGeometry.FunctionFieldBSD
open ReaderFFBSDB
open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

variable {K : Type} [Field K] (D : CurveData.{0}) (e : D.K ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)
  (G : AGp (AlgebraicGeometry.Sp D.K)) (he : G.over = (FFBSDTransA.avB e A).X)
  (hg : (he ▸ G.overGrp : CategoryTheory.GrpObj (FFBSDTransA.avB e A).X) = (FFBSDTransA.avB e A).grp)
  (ℓ : ℕ) [Fact ℓ.Prime]
  (w : D.Place → ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
  (hc : ∀ x (a : K), c x ((w x).toKv a) = algebraMap D.K (D.Kv x) (e.symm a))
  (hv : ∀ x (z : (w x).Kv), Valued.v (c x z) ≤ 1 ↔ Valued.v z ≤ 1)

include hc hv in
/-- **Reader A's `det(1 - Fr T | H¹^{I_v})` over `ℚ_ℓ` is reader B's local factor at `x`.** -/
theorem localPolyQl_eq (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (x : D.Place) (cA : ReaderFFBSDA.LocalChoice (w x))
    (τF : (w x).Galv) (hF : cA.toLocalEmb.Over cA.frob τF) :
    ReaderFFBSDA.localPolyQl ℓ A cA =
      (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).localPoly
        (IsInertia D x) (FFBSDShaGen.galvE D w c x τF) := by
  haveI := FFBSDH1A.finiteDimensional_h1 D e A G he hg ℓ a hℓ x
    (FFBSDShaGen.sigmaG D e w c hc x cA.toLocalEmb)
  have hinv := FFBSDInvA.inertiaInv_iff D e A G he hg ℓ w c hc hv a hℓ x cA.toLocalEmb
  have hgal := FFBSDGalA.h1Loc_gal D e A G he hg ℓ w c hc a hℓ x cA.toLocalEmb cA.frob τF hF
  have hmap : (ReaderFFBSDA.inertiaInv ℓ A cA.toLocalEmb).map
      (FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x cA.toLocalEmb)).toLinearMap =
      (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).inv
        (IsInertia D x) := by
    ext χ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hinv f).mp hf
    · intro hχ
      obtain ⟨f, rfl⟩ :=
        (FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x cA.toLocalEmb)).surjective χ
      exact ⟨f, (hinv f).mpr hχ, rfl⟩
  have stab : (∀ f ∈ ReaderFFBSDA.inertiaInv ℓ A cA.toLocalEmb,
        ReaderFFBSDA.galH1 ℓ A cA.frob f ∈ ReaderFFBSDA.inertiaInv ℓ A cA.toLocalEmb) ↔
      (∀ χ ∈ (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).inv
          (IsInertia D x),
        (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).contra
          (FFBSDShaGen.galvE D w c x τF) χ ∈
          (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).inv
            (IsInertia D x)) := by
    constructor
    · intro h χ hχ
      obtain ⟨f, rfl⟩ :=
        (FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x cA.toLocalEmb)).surjective χ
      rw [← hgal, ← hinv]
      exact h f ((hinv f).mpr hχ)
    · intro h f hf
      rw [hinv, hgal]
      exact h _ ((hinv f).mp hf)
  unfold ReaderFFBSDA.localPolyQl TateData.localPoly
  by_cases h : ∀ f ∈ ReaderFFBSDA.inertiaInv ℓ A cA.toLocalEmb,
      ReaderFFBSDA.galH1 ℓ A cA.frob f ∈ ReaderFFBSDA.inertiaInv ℓ A cA.toLocalEmb
  · rw [dif_pos ⟨h, inferInstance⟩, dif_pos (stab.mp h)]
    congr 1
    refine FFBSDTateData.charpoly_eq_of_intertwine
      ((FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x cA.toLocalEmb)).ofSubmodules _ _ hmap)
      _ _ fun f => ?_
    apply Subtype.ext
    simp only [LinearEquiv.ofSubmodules_apply, LinearMap.restrict_apply]
    exact hgal f.1
  · rw [dif_neg (fun h' => h h'.1), dif_neg (fun h' => h (stab.mpr h'))]

end FFBSDLocalPolyA
