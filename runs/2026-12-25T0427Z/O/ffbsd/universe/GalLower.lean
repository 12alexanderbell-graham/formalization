import Closure.FFUnivSpecNat

/-!
# Separable closures, Galois groups and the Galois action on points, across universes (row O176)

Run 2026-12-25T0427Z, second piece of (v4) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. For `e : K₀ ≃+* K`
with `K₀ : Type v`, `K : Type (max v w)` (the universe-heterogeneous form of run 1627Z's `FFBSDTransA.ksEquiv`,
`galEquiv`):
* **`ksEquivU e : Ks K₀ ≃+* Ks K`** over `e` (`ksEquivU_alg`), from Mathlib's `IsSepClosure.equiv`;
* **`galEquivU e : GalK K ≃* GalK K₀`** (`σ ↦ ksEquivU⁻¹ ∘ σ ∘ ksEquivU`, `galEquivU_apply`);
* **`ptsEquivLower_galPts`**: reader A's points `A(K^sep)` and `(lowerAV e A)(K₀^sep)` correspond (`ptsKs`, a group
  isomorphism), and the correspondence carries the Galois action of `σ` on `A` to that of `galEquivU e σ` on the
  lowered variety.
The continuity of `galEquivU` (Krull topologies) is not proved here.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry MonObj

namespace FFUniv

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K)

/-- `K^sep` as a `K₀`-algebra along `e`. -/
noncomputable abbrev algKsU : Algebra K₀ (ReaderFFBSDA.Ks K) :=
  ((algebraMap K (ReaderFFBSDA.Ks K)).comp e.toRingHom).toAlgebra

theorem isSepClosure_KsU : letI := algKsU e; IsSepClosure K₀ (ReaderFFBSDA.Ks K) := by
  let _ := algKsU e
  refine ⟨inferInstance, ?_⟩
  exact Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl _) (by ext; simp [RingHom.algebraMap_toAlgebra])

/-- **`K₀^sep ≅ K^sep` over `e`.** -/
noncomputable def ksEquivU : ReaderFFBSDA.Ks K₀ ≃+* ReaderFFBSDA.Ks K :=
  letI := algKsU e
  haveI := isSepClosure_KsU e
  (IsSepClosure.equiv K₀ (ReaderFFBSDA.Ks K₀) (ReaderFFBSDA.Ks K)).toRingEquiv

theorem ksEquivU_alg (a : K₀) :
    ksEquivU e (algebraMap K₀ (ReaderFFBSDA.Ks K₀) a) = algebraMap K (ReaderFFBSDA.Ks K) (e a) := by
  letI := algKsU e
  haveI := isSepClosure_KsU e
  exact (IsSepClosure.equiv K₀ (ReaderFFBSDA.Ks K₀) (ReaderFFBSDA.Ks K)).commutes a

theorem ksEquivU_comp : (algebraMap K (ReaderFFBSDA.Ks K)).comp e.toRingHom =
    (ksEquivU e).toRingHom.comp (algebraMap K₀ (ReaderFFBSDA.Ks K₀)) :=
  RingHom.ext fun a => (ksEquivU_alg e a).symm

/-- **`Gal(K^sep/K) ≅ Gal(K₀^sep/K₀)` along `ksEquivU`.** -/
noncomputable def galEquivU : ReaderFFBSDA.GalK K ≃* ReaderFFBSDA.GalK K₀ where
  toFun σ :=
    { ((ksEquivU e).trans (σ.toRingEquiv.trans (ksEquivU e).symm)) with
      commutes' := fun a => by
        change (ksEquivU e).symm (σ (ksEquivU e (algebraMap K₀ _ a))) = _
        rw [ksEquivU_alg, AlgEquiv.commutes, ← ksEquivU_alg, RingEquiv.symm_apply_apply] }
  invFun τ :=
    { ((ksEquivU e).symm.trans (τ.toRingEquiv.trans (ksEquivU e))) with
      commutes' := fun a => by
        change ksEquivU e (τ ((ksEquivU e).symm (algebraMap K _ a))) = _
        have : (ksEquivU e).symm (algebraMap K (ReaderFFBSDA.Ks K) a) =
            algebraMap K₀ (ReaderFFBSDA.Ks K₀) (e.symm a) := by
          rw [RingEquiv.symm_apply_eq, ksEquivU_alg, RingEquiv.apply_symm_apply]
        rw [this, AlgEquiv.commutes, ksEquivU_alg, RingEquiv.apply_symm_apply] }
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ τ := by ext x; simp

theorem galEquivU_apply (σ : ReaderFFBSDA.GalK K) (x : ReaderFFBSDA.Ks K₀) :
    ksEquivU e (galEquivU e σ x) = σ (ksEquivU e x) := by
  simp [galEquivU]

variable (A : ReaderFFBSDA.AbelianVariety K)

/-- **`(lowerAV e A)(K₀^sep) ≅ A(K^sep)` as groups.** -/
noncomputable def ptsKs :
    ReaderFFBSDA.Pts (lowerAV.{w, v} e A) (algebraMap K₀ (ReaderFFBSDA.Ks K₀)) ≃*
      ReaderFFBSDA.Pts A (algebraMap K (ReaderFFBSDA.Ks K)) :=
  ptsEquivLower.{w, v} e A (ksEquivU e) _ _ (ksEquivU_comp e)

/-- **The correspondence is Galois-equivariant.** -/
theorem ptsKs_galPts (σ : ReaderFFBSDA.GalK K)
    (g : ReaderFFBSDA.Pts (lowerAV.{w, v} e A) (algebraMap K₀ (ReaderFFBSDA.Ks K₀))) :
    ptsKs e A (ReaderFFBSDA.ptsMap _ _ (galEquivU e σ).toRingHom
        (RingHom.ext fun x => (galEquivU e σ).commutes x) ≫ g) =
      ReaderFFBSDA.ptsMap _ _ σ.toRingHom (RingHom.ext fun x => σ.commutes x) ≫ ptsKs e A g :=
  ptsEquivLower_ptsMap.{w, v} e A (ksEquivU e) _ _ (ksEquivU_comp e) (ksEquivU e) _ _ (ksEquivU_comp e)
    (galEquivU e σ).toRingHom σ.toRingHom (RingHom.ext fun x => (galEquivU_apply e σ x).symm) _ _ g

end FFUniv
