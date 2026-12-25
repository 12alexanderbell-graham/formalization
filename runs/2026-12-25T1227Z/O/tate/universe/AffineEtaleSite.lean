import Closure.UnivAffineEtaleULift

/-!
# The topologies of the two affine étale sites agree along `liftAE` (general tool)

Run 2026-12-25T1227Z, piece (u3b) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.

* `mem_topology_iff`: a sieve covers in Mathlib's `Scheme.AffineEtale.topology S` iff its arrows are jointly
  surjective on prime spectra (any scheme `S`);
* **`liftAE_isDenseSubsite`**: `liftAE Y₀` exhibits `(Y₀.AffineEtale, topology Y₀)` as a dense subsite of the lift's
  affine étale site; with `liftAE` an equivalence, `equivAE.inverse` is a dense subsite too, so
* **`sheafEquivAE A`**: `Sheaf (topology Y₀) A ≌ Sheaf (topology (schemeLift.obj Y₀)) A`, for every category `A`.
-/

universe w v u t s

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology FFUniv

set_option backward.isDefEq.respectTransparency.types false

namespace UnivAffineEtale

/-- Mathlib's small étale site: covers are jointly surjective (reader B's `mem_smallEtale`, any universe). -/
theorem mem_smallEtale' (X : Scheme.{u}) (U : X.Etale) (R : Sieve U) :
    R ∈ X.smallEtaleTopology U ↔
      ∀ x : U.left, ∃ (V : X.Etale) (f : V ⟶ U) (v : V.left), R f ∧ f.left v = x := by
  have e := Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
    (P := @Etale.{u}) (Q := @Etale.{u}) X le_rfl
  have key := Scheme.mem_toGrothendieck_smallPretopology (P := @Etale.{u}) (Q := @Etale.{u})
    (S := X) U R
  rw [← e] at key
  refine Iff.trans key ?_
  constructor
  · intro h x
    obtain ⟨V, f, v, hR, -, hv⟩ := h x
    exact ⟨V, f, v, hR, hv⟩
  · intro h x
    obtain ⟨V, f, v, hR, hv⟩ := h x
    exact ⟨V, f, v, hR, inferInstanceAs (Etale f.left), hv⟩

/-- **Covers of the small affine étale site are jointly surjective on prime spectra.** -/
theorem mem_topology_iff {S : Scheme.{u}} (X : S.AffineEtale) (R : Sieve X) :
    R ∈ Scheme.AffineEtale.topology S X ↔
      ∀ x : PrimeSpectrum X.left.unop, ∃ (Y : S.AffineEtale) (g : Y ⟶ X) (y : PrimeSpectrum Y.left.unop),
        R g ∧ PrimeSpectrum.comap g.left.unop.hom y = x := by
  rw [Scheme.AffineEtale.topology, Functor.mem_inducedTopology_iff_of_isCoverDense, mem_smallEtale']
  constructor
  · intro h x
    obtain ⟨V, f, v, ⟨W, a, b, ha, hf⟩, hv⟩ := h x
    refine ⟨W, a, b.left.base v, ha, ?_⟩
    rw [← hv, hf]
    rfl
  · intro h x
    obtain ⟨Y, g, y, hg, hy⟩ := h x
    exact ⟨(Scheme.AffineEtale.Spec S).obj Y, (Scheme.AffineEtale.Spec S).map g, y,
      ⟨Y, g, 𝟙 _, hg, (Category.id_comp _).symm⟩, hy⟩

/-- Points of `Spec (ULift R)` are points of `Spec R`. -/
noncomputable def dn (R : CommRingCat.{v}) :
    PrimeSpectrum (CommRingCat.uliftFunctor.{w, v}.obj R) ≃ PrimeSpectrum R :=
  (PrimeSpectrum.comapEquiv (ULift.ringEquiv.{v, w} (R := R))).toEquiv

theorem dn_comap {R S : CommRingCat.{v}} (g : R ⟶ S) (q : PrimeSpectrum (CommRingCat.uliftFunctor.{w, v}.obj S)) :
    dn.{w, v} R (PrimeSpectrum.comap (CommRingCat.uliftFunctor.{w, v}.map g).hom q) =
      PrimeSpectrum.comap g.hom (dn.{w, v} S q) := rfl

variable (Y₀ : Scheme.{v})

/-- **`liftAE` exhibits the affine étale site of `Y₀` as a dense subsite of that of its lift.** -/
instance liftAE_isDenseSubsite : (liftAE.{w, v} Y₀).IsDenseSubsite (Scheme.AffineEtale.topology Y₀)
    (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) where
  functorPushforward_mem_iff {X S} := by
    rw [mem_topology_iff, mem_topology_iff]
    constructor
    · intro h x
      obtain ⟨Z, f, z, ⟨Y, g, k, hg, hf⟩, hz⟩ := h ((dn.{w, v} X.left.unop).symm x)
      refine ⟨Y, g, dn.{w, v} Y.left.unop (PrimeSpectrum.comap k.left.unop.hom z), hg, ?_⟩
      have hfz : PrimeSpectrum.comap f.left.unop.hom z = PrimeSpectrum.comap
          (CommRingCat.uliftFunctor.{w, v}.map g.left.unop).hom (PrimeSpectrum.comap k.left.unop.hom z) := by
        subst hf; rfl
      exact (dn_comap.{w, v} _ _).symm.trans ((congrArg (dn.{w, v} X.left.unop) hfz.symm).trans
        ((congrArg (dn.{w, v} X.left.unop) hz).trans (Equiv.apply_symm_apply _ _)))
    · intro h x
      obtain ⟨Y, g, y, hg, hy⟩ := h (dn.{w, v} X.left.unop x)
      refine ⟨(liftAE.{w, v} Y₀).obj Y, (liftAE.{w, v} Y₀).map g, (dn.{w, v} Y.left.unop).symm y,
        ⟨Y, g, 𝟙 _, hg, (Category.id_comp _).symm⟩, ?_⟩
      apply (dn.{w, v} X.left.unop).injective
      change dn.{w, v} X.left.unop (PrimeSpectrum.comap (CommRingCat.uliftFunctor.{w, v}.map g.left.unop).hom
        ((dn.{w, v} Y.left.unop).symm y)) = _
      rw [dn_comap, Equiv.apply_symm_apply, hy]

instance : (equivAE.{w, v} Y₀).functor.IsDenseSubsite (Scheme.AffineEtale.topology Y₀)
    (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) :=
  liftAE_isDenseSubsite.{w, v} Y₀

instance : (equivAE.{w, v} Y₀).inverse.IsCocontinuous (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀))
    (Scheme.AffineEtale.topology Y₀) :=
  (Adjunction.isCocontinuous_iff_coverPreserving _ _ (equivAE.{w, v} Y₀).symm.toAdjunction).mpr
    (Functor.IsDenseSubsite.coverPreserving (Scheme.AffineEtale.topology Y₀)
      (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) (liftAE.{w, v} Y₀))

instance equivAE_inverse_isDenseSubsite : (equivAE.{w, v} Y₀).inverse.IsDenseSubsite
    (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) (Scheme.AffineEtale.topology Y₀) :=
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _ _

/-- **Sheaves on the two affine étale sites, any coefficients.** -/
noncomputable def sheafEquivAE (A : Type t) [Category.{s} A] :
    Sheaf (Scheme.AffineEtale.topology Y₀) A ≌ Sheaf (Scheme.AffineEtale.topology (schemeLift.{w, v}.obj Y₀)) A :=
  (equivAE.{w, v} Y₀).sheafCongr _ _ A

end UnivAffineEtale
