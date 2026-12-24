import Closure.FFBSDGalA
import Closure.FFBSDResidueA
import Closure.FFBSDRestrictA

/-!
# Reader A's inertia invariants are reader B's, along `h1Loc` (O176, piece (a5), invariants)

Run 2026-12-24T2227Z. Over any reader-B curve (setting of `FFBSDShaGen`, with `c x` preserving valuation `≤ 1`, the
`hv` of `FFBSDResidueA`), for reader A's local embedding `e'` at `w x` and OpenAI's `TateData` `T` on `L_x`:

* `fixed_iff` (general): `χ ∘ ρ(g)⁻¹ = χ ↔ χ ∘ ρ(g) = χ` for a linear automorphism;
* **`inertiaInv_iff`**: `f ∈ inertiaInv ℓ A e'` (reader A: fixed by every restriction of a local inertia element)
  iff `h1Loc f ∈ T.inv (IsInertia D x)` (reader B: fixed by the local inertia group), using
  `FFBSDRestrictA.exists_over` (every local element restricts), `FFBSDResidueA.inertia_iff` and `FFBSDGalA.h1Loc_gal`.
-/

noncomputable section

namespace FFBSDInvA

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity OAI.AlgebraicGeometry.FunctionFieldBSD
open ReaderFFBSDB
open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

/-- `χ ∘ ρ⁻¹ = χ ↔ χ ∘ ρ = χ`. -/
theorem fixed_iff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (ρ : V ≃ₗ[R] V) (χ : Module.Dual R V) :
    (ρ⁻¹ : V ≃ₗ[R] V).toLinearMap.dualMap χ = χ ↔ ρ.toLinearMap.dualMap χ = χ := by
  constructor
  · intro h
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun h (ρ v)
    simp only [LinearMap.dualMap_apply, LinearEquiv.coe_coe] at this ⊢
    rw [show (ρ⁻¹ : V ≃ₗ[R] V) (ρ v) = v from ρ.symm_apply_apply v] at this
    exact this.symm
  · intro h
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun h ((ρ⁻¹ : V ≃ₗ[R] V) v)
    simp only [LinearMap.dualMap_apply, LinearEquiv.coe_coe] at this ⊢
    rw [show ρ ((ρ⁻¹ : V ≃ₗ[R] V) v) = v from ρ.apply_symm_apply v] at this
    exact this.symm

variable {K : Type} [Field K] (D : CurveData.{0}) (e : D.K ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)
  (G : AGp (AlgebraicGeometry.Sp D.K)) (he : G.over = (FFBSDTransA.avB e A).X)
  (hg : (he ▸ G.overGrp : CategoryTheory.GrpObj (FFBSDTransA.avB e A).X) = (FFBSDTransA.avB e A).grp)
  (ℓ : ℕ) [Fact ℓ.Prime]
  (w : D.Place → ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
  (hc : ∀ x (a : K), c x ((w x).toKv a) = algebraMap D.K (D.Kv x) (e.symm a))
  (hv : ∀ x (z : (w x).Kv), Valued.v (c x z) ≤ 1 ↔ Valued.v z ≤ 1)

theorem mem_inertiaInv_iff {x : D.Place} (e' : ReaderFFBSDA.LocalEmb (w x)) (f : ReaderFFBSDA.H1 ℓ A) :
    f ∈ ReaderFFBSDA.inertiaInv ℓ A e' ↔ ∀ σ ∈ ReaderFFBSDA.inertia e', ReaderFFBSDA.galH1 ℓ A σ f = f := by
  simp only [ReaderFFBSDA.inertiaInv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

theorem mem_inv_iff {L : Type} [Field L] [Algebra D.K L] {Γ : Type} [Group Γ] {act : Γ →* (L ≃ₐ[D.K] L)}
    {AB : ReaderFFBSDB.AbelianVariety D.K} (T : TateData AB ℓ L Γ act) (P : Γ → Prop) (χ : T.H1) :
    χ ∈ T.inv P ↔ ∀ g, P g → (T.ρ g).toLinearMap.dualMap χ = χ := by
  simp only [TateData.inv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, Set.mem_ofPred_eq]

include hv in
/-- **Reader A's inertia invariants are reader B's local inertia invariants**, along `h1Loc`. -/
theorem inertiaInv_iff (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0) (x : D.Place) (e' : ReaderFFBSDA.LocalEmb (w x))
    (f : ReaderFFBSDA.H1 ℓ A) :
    f ∈ ReaderFFBSDA.inertiaInv ℓ A e' ↔
      FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x e') f ∈
        (FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).inv
          (IsInertia D x) := by
  rw [mem_inertiaInv_iff, mem_inv_iff]
  constructor
  · intro h g hgI
    obtain ⟨σ, hσ⟩ := FFBSDRestrictA.exists_over e' ((FFBSDShaGen.galvE D w c x).symm g)
    have hτ : ReaderFFBSDA.IsInertiaLoc (w x) ((FFBSDShaGen.galvE D w c x).symm g) := by
      rw [FFBSDResidueA.inertia_iff D w c hv, MulEquiv.apply_symm_apply]
      exact hgI
    have h1 := FFBSDGalA.h1Loc_gal D e A G he hg ℓ w c hc a hℓ x e' σ _ hσ f
    rw [h σ ⟨_, hσ, hτ⟩, MulEquiv.apply_symm_apply] at h1
    exact (fixed_iff ((FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).ρ g)
      _).mp h1.symm
  · rintro h σ ⟨τ, hσ, hτ⟩
    have hgI := (FFBSDResidueA.inertia_iff D w c hv x τ).mp hτ
    apply (FFBSDH1A.h1Loc D e A G he hg ℓ a hℓ x (FFBSDShaGen.sigmaG D e w c hc x e')).injective
    rw [FFBSDGalA.h1Loc_gal D e A G he hg ℓ w c hc a hℓ x e' σ τ hσ f]
    exact (fixed_iff ((FFBSDTateExists.tateData G (FFBSDTransA.avB e A) he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).ρ
      (FFBSDShaGen.galvE D w c x τ)) _).mpr (h _ hgI)

end FFBSDInvA
