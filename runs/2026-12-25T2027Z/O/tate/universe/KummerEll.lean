import Closure.UnivKappaLift

/-!
# The Kummer boundary along the universe lift, with any identification of `ℤ` (piece (u4)(a))

Run 2026-12-25T2027Z, step 2(a) of `STATE.md` (run 2026-12-25T1827Z): run 1427Z's `UnivKummerLift.liftDelta` is stated
with `UnivConstLift.liftZZ`, whose sections are not visible; the rest of (u4) identifies the constant sheaf by
`UnivKappaLift.ell` (section `σ(1)`). Its proof never unfolds `liftZZ`, so it is restated here for ANY morphism
`e : A ⟶ liftSh ℤ` in front (**`liftDelta_gen`**, the same proof) and applied to `ell.inv` (**`liftDelta_ell`**).
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Abelian FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivKummerEll

noncomputable section

open UnivGmLift UnivKummerLift

variable (Y₀ : Scheme.{v})

/-- **The Kummer boundary along the universe lift, with any morphism into the lifted `ℤ` in front.** -/
theorem liftDelta_gen (N : ℕ) (hS : (kummer Y₀ N).ShortExact) (hS' : (kummer (schemeLift.{w, v}.obj Y₀) N).ShortExact)
    {A : Sheaf (SheafHTransport.JU (schemeLift.{w, v}.obj Y₀)) AddCommGrpCat.{max v w + 1}}
    (e : A ⟶ (UnivEtaleSheaf.liftSh.{w, v} Y₀).obj (UnivConstLift.ZZ Y₀))
    (x : Ext.{v + 1} (UnivConstLift.ZZ Y₀) (Gm Y₀) 1) :
    (Ext.mk₀ e).comp
        ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 (x.comp hS.extClass rfl)).comp
          (Ext.mk₀ (liftMu.{w, v} Y₀ N).hom) (add_zero 2)) (zero_add 2) =
      ((Ext.mk₀ e).comp
        ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 1 x).comp (Ext.mk₀ (liftGm.{w, v} Y₀).hom) (add_zero 1))
          (zero_add 1)).comp hS'.extClass rfl := by
  haveI := additive_liftSh.{w, v} Y₀
  haveI := preservesFiniteLimits_liftSh.{w, v} Y₀
  haveI := preservesFiniteColimits_liftSh.{w, v} Y₀
  have hm := hS.map_of_exact (UnivEtaleSheaf.liftSh.{w, v} Y₀)
  have key : hm.extClass.comp (Ext.mk₀ (liftMu.{w, v} Y₀ N).hom) (add_zero 1) =
      (Ext.mk₀ (liftGm.{w, v} Y₀).hom).comp hS'.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality hm hS' (liftKummer.{w, v} Y₀ N).hom
  rw [extEquivLift_comp_extClass.{w, v} Y₀ _ hS 1 x, Ext.comp_assoc_of_third_deg_zero, key,
    ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ _ (zero_add 1) rfl (by omega)).symm

/-- **The Kummer boundary along the universe lift, with `ell`** (reader B's `ℤ` of the lift, section `σ(1)`). -/
theorem liftDelta_ell (N : ℕ) (hS : (kummer Y₀ N).ShortExact)
    (hS' : (kummer (schemeLift.{w, v}.obj Y₀) N).ShortExact) (x : Ext.{v + 1} (UnivConstLift.ZZ Y₀) (Gm Y₀) 1) :
    (Ext.mk₀ (UnivKappaLift.ell.{w, v} Y₀).inv).comp
        ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 (x.comp hS.extClass rfl)).comp
          (Ext.mk₀ (liftMu.{w, v} Y₀ N).hom) (add_zero 2)) (zero_add 2) =
      ((Ext.mk₀ (UnivKappaLift.ell.{w, v} Y₀).inv).comp
        ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 1 x).comp (Ext.mk₀ (liftGm.{w, v} Y₀).hom) (add_zero 1))
          (zero_add 1)).comp hS'.extClass rfl :=
  liftDelta_gen.{w, v} Y₀ N hS hS' (UnivKappaLift.ell.{w, v} Y₀).inv x

end

end UnivKummerEll
