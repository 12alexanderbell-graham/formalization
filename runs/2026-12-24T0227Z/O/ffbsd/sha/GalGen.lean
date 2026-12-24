import Closure.FFBSDGalStalk

/-!
# Every self-generization of OpenAI's geometric point `pt K Ω` is a Galois element

Run 2026-12-24T0227Z, O176 FunctionFieldBSD, first sub-piece of P4 (`../ROUTE.md`). General tool, any field `K`,
`Ω` algebraically closed and algebraic over `K`.

OpenAI's generizations `(EtSite X).Gen x y` are lifts of `y` along `x.locMap` (`Site.Gen.liftLocEquiv`); its Galois
action on stalks uses only `Edge.gen σ` (`Site.Gen.ofField` of `Spec σ`). Here:

* `jOf g : x.O →ₐ[K] Ω`, the ring map of a generization `g : pt K Ω → pt K Ω`;
* **`gen_surj`**: every such `g` is `Edge.gen σ` for some `σ : Gal(Ω/K)` (the two `K`-embeddings `x.val` and `jOf g`
  of the separable closure `x.O` differ by an automorphism of `separableClosure K Ω`, which extends to `Ω`);
* **`gen_injective`**: `Edge.gen` is injective (an automorphism fixing `separableClosure K Ω` is the identity,
  run 0027Z's `fixes_of_sep`).

So `Gal(Ω/K) ≃ Gen(pt K Ω, pt K Ω)`: a value of any sheaf along any generization between copies of `pt K Ω` is a
Galois translate, whatever path OpenAI's `Edge.path` chose (piece P4's Arrow of extension sheaves needs this).
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDGen

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

attribute [local instance] FFBSDLoc.fieldO

/-- The ring map `x.O → Ω` of a self-generization of `pt K Ω`. -/
def jOf (g : (Edge.site K).Gen (Edge.pt K Ω) (Edge.pt K Ω)) : (FFBSDGalPt.x K Ω).O →ₐ[K] Ω :=
  { Sp.pre (Site.Gen.liftLoc g).hom with
    commutes' := fun c => by
      have h : Sp.map ((Sp.pre (Site.Gen.liftLoc g).hom).comp (algebraMap K (FFBSDGalPt.x K Ω).O)) =
          Sp.map (algebraMap K Ω) := by
        rw [Sp.map_comp, Sp.map_pre, ← FFBSDStalk.locMap_eq]
        exact (Site.Gen.liftLoc g).fac.trans (Edge.pt_hom K Ω)
      exact DFunLike.congr_fun (spMap_inj h) c }

lemma jOf_apply (g : (Edge.site K).Gen (Edge.pt K Ω) (Edge.pt K Ω)) (a : (FFBSDGalPt.x K Ω).O) :
    jOf g a = Sp.pre (Site.Gen.liftLoc g).hom a := rfl

/-- The ring map of `Edge.gen σ` is `σ ∘ x.val`. -/
lemma liftLoc_gen (σ : Gal(Ω/K)) :
    (Site.Gen.liftLoc (Edge.gen σ)).hom = Sp.map ((σ : Ω →+* Ω).comp (FFBSDGalPt.x K Ω).val) := by
  rw [Edge.gen, Site.Gen.ofField, Site.Gen.liftLoc_ofLift]
  change Edge.sp σ ≫ (OverPoint.locPt (Edge.pt K Ω)).hom = _
  rw [OverPoint.locPt_hom, Edge.sp, Sp.map_comp]
  rfl

/-- **Every self-generization of `pt K Ω` is `Edge.gen σ`.** -/
theorem gen_surj (g : (Edge.site K).Gen (Edge.pt K Ω) (Edge.pt K Ω)) : ∃ σ : Gal(Ω/K), Edge.gen σ = g := by
  haveI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  haveI : Normal K Ω := IsAlgClosure.normal K Ω
  let ψ := (FFBSDGalRes.eS (FFBSDGalPt.valK K Ω)).symm.trans (FFBSDGalRes.eS (jOf g))
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := separableClosure K Ω) Ω ψ
  refine ⟨σ, Site.Gen.liftLoc_injective (OverPoint.Lift.ext ?_)⟩
  rw [liftLoc_gen, ← Sp.map_pre (Site.Gen.liftLoc g).hom]
  congr 1
  ext a
  have hc := AlgEquiv.restrictNormal_commutes σ (separableClosure K Ω)
    (FFBSDGalRes.eS (FFBSDGalPt.valK K Ω) a)
  change σ (FFBSDGalPt.valK K Ω a) = jOf g a
  rw [← FFBSDGalRes.eS_coe (FFBSDGalPt.valK K Ω) a]
  refine hc.symm.trans ?_
  change ((AlgEquiv.restrictNormalHom (separableClosure K Ω) σ (FFBSDGalRes.eS (FFBSDGalPt.valK K Ω) a) :
    separableClosure K Ω) : Ω) = jOf g a
  rw [hσ]
  change ((FFBSDGalRes.eS (jOf g) ((FFBSDGalRes.eS (FFBSDGalPt.valK K Ω)).symm
    (FFBSDGalRes.eS (FFBSDGalPt.valK K Ω) a)) : separableClosure K Ω) : Ω) = jOf g a
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- **`Edge.gen` is injective.** -/
theorem gen_injective : Function.Injective (Edge.gen (k := K) (Ω := Ω)) := by
  intro σ τ h
  have h1 := congrArg (fun g => (Site.Gen.liftLoc g).hom) h
  simp only [liftLoc_gen] at h1
  have h2 := spMap_inj h1
  have hfix : τ⁻¹ * σ ∈ (⊤ ⊓ separableClosure K Ω).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    obtain ⟨l, hl⟩ := FFBSDGalRes.ιS_surjective (FFBSDGalPt.valK K Ω) ⟨y, hy.2⟩
    have hy' : FFBSDGalPt.valK K Ω l = y := congrArg Subtype.val hl
    rw [← hy']
    have := DFunLike.congr_fun h2 l
    change σ (FFBSDGalPt.valK K Ω l) = τ (FFBSDGalPt.valK K Ω l) at this
    change τ⁻¹ (σ (FFBSDGalPt.valK K Ω l)) = FFBSDGalPt.valK K Ω l
    rw [this]
    exact τ.symm_apply_apply _
  have h3 := FFBSDGal.fixes_of_sep ⊤ (τ⁻¹ * σ) hfix
  rw [IntermediateField.fixingSubgroup_top, Subgroup.mem_bot, inv_mul_eq_one] at h3
  exact h3.symm

end FFBSDGen
