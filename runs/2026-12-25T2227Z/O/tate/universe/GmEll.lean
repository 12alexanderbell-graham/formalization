import Closure.UnivSheafifyLift
import Closure.UnivPushLift
import Closure.UnivKummerLift

/-!
# Reader B's `𝔾_m` and `μ_N` along the universe lift, with sections visible (piece (u4))

Run 2026-12-25T2227Z, step 2 of `STATE.md` (run 2026-12-25T2027Z): before `gmMap`, `muMap` can be moved along the lift,
`𝔾_m` must be identified across the lift by a map whose sections are known: run 1427Z's `UnivGmLift.liftGm` goes
through the small affine étale site and its sections are not visible (as run 1227Z's `liftZZ` was not, which run
1827Z replaced by `ell`). Here the identification is `UnivSheafifyLift.eIso` for

* the dense subsite `liftEtU Y₀` of reader B's site of the lift (`isCoverDense_liftEtU`; locally full since full),
* the chain of sheaf equivalences `UnivEtaleSheaf.chain Y₀`, whose inverse is restriction along `liftEtU`
  (`UnivPushLift.chainInvU`),
* the units presheaves of `Y₀` and of its lift, compared on lifted étale schemes by **`theta`** (`Γ` of the lift is
  `ULift Γ`, units of `ULift R` are `ULift` of units),

so that **`eGm_fac`**: on the class of a unit `u` of `Γ(V)` over an étale `V → Y₀`, read on `liftEtU V` through
`iota`, `eGm` is the class of `θ u` (the same unit, in `Γ(L V) = ULift Γ(V)`).

Then `muE`, `kummerE`, **`liftDelta_e`**: run 1427Z's Kummer sequence and boundary along the lift, with `eGm` and
`muE` (any morphism into the lifted `ℤ` in front, as run 2027Z's `liftDelta_gen`).
-/

universe w v u

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivGmEll

noncomputable section

variable (Y₀ : Scheme.{v})

/-! ## `liftEtU` is a dense subsite of reader B's site of the lift -/

instance isCoverDense_liftEtU :
    (UnivBaseLift.liftEtU.{w, v} Y₀).IsCoverDense (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) where
  is_cover U := by
    let L := schemeLift.{w, v}.obj Y₀
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    refine GrothendieckTopology.superset_covering _ ?_
      ((UnivEtLift.liftEt.{w, v} Y₀).is_cover_of_isCoverDense L.smallEtaleTopology _)
    rintro W f ⟨⟨Y, lift, map, fac⟩⟩
    refine ⟨(ULiftHom.equiv.functor : L.Etale ⥤ SheafHTransport.EtU L).obj ((UnivEtLift.liftEt.{w, v} Y₀).obj Y),
      (ULiftHom.equiv.functor : L.Etale ⥤ SheafHTransport.EtU L).map map, lift, ?_, fac.symm⟩
    exact ⟨⟨(ULiftHom.equiv.functor : Y₀.Etale ⥤ SheafHTransport.EtU Y₀).obj Y, 𝟙 _,
      (ULiftHom.equiv.functor : L.Etale ⥤ SheafHTransport.EtU L).map map, Category.id_comp _⟩⟩

instance isLocallyFull_liftEtU :
    (UnivBaseLift.liftEtU.{w, v} Y₀).IsLocallyFull (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) :=
  inferInstance

/-! ## The units presheaves on lifted étale schemes -/

/-- **The units presheaf of `Y₀`, lifted, is the units presheaf of the lift on lifted étale schemes.** -/
def theta : UnivGmLift.unitsPresheaf Y₀ ⋙ AddCommGrpCat.uliftFunctor.{w + 1, v + 1} ≅
    (UnivBaseLift.liftEtU.{w, v} Y₀).op ⋙ UnivGmLift.unitsPresheaf (schemeLift.{w, v}.obj Y₀) :=
  NatIso.ofComponents (fun V => UnivGmLift.uliftUlift.{w, v}.app _ ≪≫
      AddCommGrpCat.uliftFunctor.{max v w + 1, max v w}.mapIso (UnivGmLift.unitsUlift.{w, v}.app _).symm)
    (fun f => by
      ext x
      rfl)

/-! ## `𝔾_m` along the lift -/

/-- **`liftSh` sends reader B's `𝔾_m` of `Y₀` to reader B's `𝔾_m` of the lift**, with sections visible
(`eGm_fac`). -/
def eGm : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (UnivGmLift.Gm Y₀) ≅ UnivGmLift.Gm (schemeLift.{w, v}.obj Y₀) :=
  haveI := UnivSheafUlift.hasSheafifyBig.{0, v + 1} (SheafHTransport.JU Y₀)
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.hasSheafifyBig.{0, max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  UnivSheafifyLift.eIso (UnivBaseLift.liftEtU.{w, v} Y₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
    (UnivEtaleSheaf.chain.{w, v} Y₀) (UnivPushLift.chainInvU.{w, v} Y₀) (UnivGmLift.unitsPresheaf Y₀)
    (UnivGmLift.unitsPresheaf (schemeLift.{w, v}.obj Y₀)) (theta.{w, v} Y₀)

/-- **Sections of `eGm`**: the class of a unit, lifted and read on the lifted étale scheme through `iota`, goes to the
class of the same unit of the lift. -/
theorem eGm_fac :
    haveI := UnivSheafUlift.hasSheafifyBig.{0, v + 1} (SheafHTransport.JU Y₀)
    haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
    haveI := UnivSheafUlift.hasSheafifyBig.{0, max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
    haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Y₀)
    Functor.whiskerRight (toSheafify (SheafHTransport.JU Y₀) (UnivGmLift.unitsPresheaf Y₀))
        AddCommGrpCat.uliftFunctor.{w + 1, v + 1} ≫
      (UnivSheafifyLift.iota (UnivBaseLift.liftEtU.{w, v} Y₀) (UnivEtaleSheaf.chain.{w, v} Y₀)
        (UnivPushLift.chainInvU.{w, v} Y₀) ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).obj
          (UnivGmLift.Gm Y₀))).hom ≫
      Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Y₀).op (eGm.{w, v} Y₀).hom.hom =
    (theta.{w, v} Y₀).hom ≫ Functor.whiskerLeft (UnivBaseLift.liftEtU.{w, v} Y₀).op
      (toSheafify (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) (UnivGmLift.unitsPresheaf (schemeLift.{w, v}.obj Y₀))) :=
  haveI := UnivSheafUlift.hasSheafifyBig.{0, v + 1} (SheafHTransport.JU Y₀)
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.hasSheafifyBig.{0, max v w + 1} (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀))
  haveI := UnivSheafUlift.preservesSheafificationUlift.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  UnivSheafifyLift.eIso_fac (UnivBaseLift.liftEtU.{w, v} Y₀) AddCommGrpCat.uliftFunctor.{w + 1, v + 1}
    (UnivEtaleSheaf.chain.{w, v} Y₀) (UnivPushLift.chainInvU.{w, v} Y₀) (UnivGmLift.unitsPresheaf Y₀)
    (UnivGmLift.unitsPresheaf (schemeLift.{w, v}.obj Y₀)) (theta.{w, v} Y₀)

/-! ## `μ_N`, the Kummer sequence and its boundary, with `eGm` -/

open UnivGmLift UnivKummerLift

/-- `μ_N` along the lift, with any identification `e` of `𝔾_m`. -/
def muOf (e : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (Gm Y₀) ≅ Gm (schemeLift.{w, v}.obj Y₀)) (N : ℕ) :
    (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (mu Y₀ N) ≅ mu (schemeLift.{w, v}.obj Y₀) N :=
  haveI := additive_liftSh.{w, v} Y₀
  haveI := preservesFiniteLimits_liftSh.{w, v} Y₀
  PreservesKernel.iso (UnivEtaleSheaf.liftSh.{w, v} Y₀) (N • 𝟙 (Gm Y₀)) ≪≫
    kernel.mapIso _ _ e e (by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
        Category.comp_id])

theorem muOf_hom_ι (e : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (Gm Y₀) ≅ Gm (schemeLift.{w, v}.obj Y₀)) (N : ℕ) :
    (muOf.{w, v} Y₀ e N).hom ≫ kernel.ι (N • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) =
      (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (kernel.ι (N • 𝟙 (Gm Y₀))) ≫ e.hom := by
  haveI := additive_liftSh.{w, v} Y₀
  haveI := preservesFiniteLimits_liftSh.{w, v} Y₀
  simp only [muOf, Iso.trans_hom, Category.assoc, kernel.mapIso_hom, kernel.lift_ι, PreservesKernel.iso_hom,
    kernelComparison_comp_ι_assoc]

/-- The Kummer sequence along the lift, with any identification `e` of `𝔾_m`. -/
def kummerOf (e : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (Gm Y₀) ≅ Gm (schemeLift.{w, v}.obj Y₀)) (N : ℕ) :
    haveI := additive_liftSh.{w, v} Y₀
    (kummer Y₀ N).map (UnivEtaleSheaf.liftSh.{w, v} Y₀) ≅ kummer (schemeLift.{w, v}.obj Y₀) N :=
  haveI := additive_liftSh.{w, v} Y₀
  ShortComplex.isoMk (muOf.{w, v} Y₀ e N) e e (muOf_hom_ι.{w, v} Y₀ e N) (by
    change e.hom ≫ (N • 𝟙 _) = (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (N • 𝟙 _) ≫ e.hom
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id,
      Category.id_comp])

/-- **The Kummer boundary along the universe lift**, with any identification `e` of `𝔾_m` (here: `eGm`) and any
morphism `z` into the lifted `ℤ` in front (here: `UnivKappaLift.ell`). -/
theorem liftDelta_of (e : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (Gm Y₀) ≅ Gm (schemeLift.{w, v}.obj Y₀)) (N : ℕ)
    (hS : (kummer Y₀ N).ShortExact) (hS' : (kummer (schemeLift.{w, v}.obj Y₀) N).ShortExact)
    {A : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}}
    (z : A ⟶ (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (UnivConstLift.ZZ Y₀))
    (x : Ext.{v + 1} (UnivConstLift.ZZ Y₀) (Gm Y₀) 1) :
    (Ext.mk₀ z).comp
        ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 (x.comp hS.extClass rfl)).comp
          (Ext.mk₀ (muOf.{w, v} Y₀ e N).hom) (add_zero 2)) (zero_add 2) =
      ((Ext.mk₀ z).comp
        ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 1 x).comp (Ext.mk₀ e.hom) (add_zero 1))
          (zero_add 1)).comp hS'.extClass rfl := by
  haveI := additive_liftSh.{w, v} Y₀
  haveI := preservesFiniteLimits_liftSh.{w, v} Y₀
  haveI := preservesFiniteColimits_liftSh.{w, v} Y₀
  have hm := hS.map_of_exact (UnivEtaleSheaf.liftSh.{w, v} Y₀)
  have key : hm.extClass.comp (Ext.mk₀ (muOf.{w, v} Y₀ e N).hom) (add_zero 1) =
      (Ext.mk₀ e.hom).comp hS'.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hm hS' (kummerOf.{w, v} Y₀ e N).hom
  rw [extEquivLift_comp_extClass.{w, v} Y₀ _ hS 1 x, Ext.comp_assoc_of_third_deg_zero, key,
    ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ _ (zero_add 1) rfl (by omega)).symm

/-- The change of level along the lift, with any identification `e` of `𝔾_m`. -/
theorem muOf_trans (e : (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (Gm Y₀) ≅ Gm (schemeLift.{w, v}.obj Y₀)) (ℓ n : ℕ) :
    (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n) ≫ (muOf.{w, v} Y₀ e (ℓ ^ n)).hom =
      (muOf.{w, v} Y₀ e (ℓ ^ (n + 1))).hom ≫ trans (schemeLift.{w, v}.obj Y₀) ℓ n := by
  have := additive_liftSh.{w, v} Y₀
  refine (cancel_mono (kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))))).1 ?_
  have h1 : trans Y₀ ℓ n ≫ kernel.ι (ℓ ^ n • 𝟙 (Gm Y₀)) = ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y₀)) :=
    kernel.lift_ι _ _ _
  have h2 : trans (schemeLift.{w, v}.obj Y₀) ℓ n ≫ kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) =
      ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) :=
    kernel.lift_ι _ _ _
  calc ((UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n) ≫ (muOf.{w, v} Y₀ e (ℓ ^ n)).hom) ≫
        kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀)))
      = (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n) ≫
          ((UnivEtaleSheaf.liftSh.{w, v} Y₀).map (kernel.ι (ℓ ^ n • 𝟙 (Gm Y₀))) ≫ e.hom) := by
        rw [Category.assoc, muOf_hom_ι]
    _ = (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n ≫ kernel.ι (ℓ ^ n • 𝟙 (Gm Y₀))) ≫
          e.hom := by rw [Functor.map_comp, Category.assoc]
    _ = ℓ • ((UnivEtaleSheaf.liftSh.{w, v} Y₀).map (kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y₀))) ≫ e.hom) := by
        rw [h1, Functor.map_nsmul, Preadditive.nsmul_comp]
    _ = ℓ • ((muOf.{w, v} Y₀ e (ℓ ^ (n + 1))).hom ≫ kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀)))) := by
        rw [muOf_hom_ι]
    _ = (muOf.{w, v} Y₀ e (ℓ ^ (n + 1))).hom ≫ (ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀)))) :=
        (Preadditive.comp_nsmul _ _ _).symm
    _ = ((muOf.{w, v} Y₀ e (ℓ ^ (n + 1))).hom ≫ trans (schemeLift.{w, v}.obj Y₀) ℓ n) ≫
          kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) := by
        rw [Category.assoc, h2]

end

end UnivGmEll
