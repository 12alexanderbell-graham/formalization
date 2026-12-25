import Closure.UnivGmLift

/-!
# Reader B's Kummer sequence and its boundary along `UnivEtaleSheaf.liftSh` (general tool)

Run 2026-12-25T1427Z, piece (u4) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.

* `liftKummer`: `liftSh` sends reader B's Kummer sequence `0 → μ_N → 𝔾_m → 𝔾_m` of `Y₀` (`kummer`, as in reader B's
  file) to that of the lift, as short complexes (`UnivGmLift.liftMu`, `UnivGmLift.liftGm` in degrees 1, 2, 3);
* `extEquivLift_comp_extClass`: `UnivEtaleSheaf.extEquivLift` commutes with composition with the `Ext¹` class of any
  short exact sequence of sheaves;
* **`liftDelta`**: the Kummer boundary `Ext¹(ℤ, 𝔾_m) → Ext²(ℤ, μ_N)` (reader B's `delta`, before the pullback to
  `X_k̄`) commutes with `extEquivLift` followed by the identifications `liftZZ`, `liftGm`, `liftMu` of the lift's
  `ℤ`, `𝔾_m`, `μ_N` with reader B's own sheaves of the lift.
-/

universe w v u

open CategoryTheory Limits AlgebraicGeometry Abelian FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivKummerLift

noncomputable section

open UnivGmLift

/-- Reader B's Kummer sequence (`ReaderTateB.kummer`), on `SheafHTransport.JU`. -/
abbrev kummer (X : Scheme.{u}) (N : ℕ) : ShortComplex (Sheaf (SheafHTransport.JU X) AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk (kernel.ι (N • 𝟙 (Gm X))) (N • 𝟙 (Gm X)) (kernel.condition _)

variable (Y₀ : Scheme.{v})

theorem liftMu_hom_ι (N : ℕ) :
    (liftMu.{w, v} Y₀ N).hom ≫ kernel.ι (N • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) =
      (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (kernel.ι (N • 𝟙 (Gm Y₀))) ≫ (liftGm.{w, v} Y₀).hom := by
  haveI := additive_liftSh.{w, v} Y₀
  haveI := preservesFiniteLimits_liftSh.{w, v} Y₀
  simp only [liftMu, Iso.trans_hom, Category.assoc, kernel.mapIso_hom, kernel.lift_ι, PreservesKernel.iso_hom,
    kernelComparison_comp_ι_assoc]

/-- **`liftSh` sends reader B's Kummer sequence of `Y₀` to reader B's Kummer sequence of the lift.** -/
def liftKummer (N : ℕ) :
    haveI := additive_liftSh.{w, v} Y₀
    (kummer Y₀ N).map (UnivEtaleSheaf.liftSh.{w, v} Y₀) ≅ kummer (schemeLift.{w, v}.obj Y₀) N :=
  haveI := additive_liftSh.{w, v} Y₀
  ShortComplex.isoMk (liftMu.{w, v} Y₀ N) (liftGm.{w, v} Y₀) (liftGm.{w, v} Y₀) (liftMu_hom_ι.{w, v} Y₀ N) (by
    change (liftGm.{w, v} Y₀).hom ≫ (N • 𝟙 _) = (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (N • 𝟙 _) ≫ (liftGm.{w, v} Y₀).hom
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id,
      Category.id_comp])

/-- `extEquivLift` commutes with the `Ext¹` class of a short exact sequence. -/
theorem extEquivLift_comp_extClass (X : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1})
    {S : ShortComplex (Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1})} (hS : S.ShortExact) (n : ℕ)
    (x : Ext.{v + 1} X S.X₃ n) :
    haveI := additive_liftSh.{w, v} Y₀
    haveI := preservesFiniteLimits_liftSh.{w, v} Y₀
    haveI := preservesFiniteColimits_liftSh.{w, v} Y₀
    UnivEtaleSheaf.extEquivLift.{w, v} Y₀ X S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ X S.X₃ n x).comp
        (hS.map_of_exact (UnivEtaleSheaf.liftSh.{w, v} Y₀)).extClass rfl := by
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.isGrothendieckAbelianBig.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  simp only [UnivEtaleSheaf.extEquivLift, AddEquiv.trans_apply, UnivSubUlift.extEquivUl_apply]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact ExtTransport.extEquiv_comp_extClass (UnivEtaleSheaf.chain.{w, v} Y₀)
    (hS.map_of_exact (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀))) n _

/-- **The Kummer boundary along the universe lift.** For `x ∈ Ext¹(ℤ, 𝔾_m)` on reader B's site of `Y₀`, its Kummer
boundary in `Ext²(ℤ, μ_N)`, moved to the lift by `extEquivLift` and identified with reader B's sheaves of the lift, is
the Kummer boundary of the moved `x`. -/
theorem liftDelta (N : ℕ) (hS : (kummer Y₀ N).ShortExact) (hS' : (kummer (schemeLift.{w, v}.obj Y₀) N).ShortExact)
    (x : Ext.{v + 1} (UnivConstLift.ZZ Y₀) (Gm Y₀) 1) :
    (Ext.mk₀ (UnivConstLift.liftZZ.{w, v} Y₀).inv).comp
        ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 (x.comp hS.extClass rfl)).comp
          (Ext.mk₀ (liftMu.{w, v} Y₀ N).hom) (add_zero 2)) (zero_add 2) =
      ((Ext.mk₀ (UnivConstLift.liftZZ.{w, v} Y₀).inv).comp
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

/-- Reader B's change of level `μ_{ℓ^{n+1}} → μ_{ℓ^n}` (`ReaderTateB.trans`, verbatim up to names). -/
def trans (Y : Scheme.{u}) (ℓ n : ℕ) : mu Y (ℓ ^ (n + 1)) ⟶ mu Y (ℓ ^ n) :=
  kernel.lift _ (ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y))) (by
    have h : ℓ ^ (n + 1) • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y)) = 0 := by
      have := kernel.condition (ℓ ^ (n + 1) • 𝟙 (Gm Y))
      rwa [Preadditive.comp_nsmul, Category.comp_id] at this
    rw [Preadditive.comp_nsmul, Category.comp_id]
    exact (smul_smul _ _ _).trans ((congrArg (· • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y)))
      (pow_succ ℓ n).symm).trans h))

/-- **`liftMu` commutes with the change of level.** -/
theorem liftMu_trans (ℓ n : ℕ) :
    (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n) ≫ (liftMu.{w, v} Y₀ (ℓ ^ n)).hom =
      (liftMu.{w, v} Y₀ (ℓ ^ (n + 1))).hom ≫ trans (schemeLift.{w, v}.obj Y₀) ℓ n := by
  have := additive_liftSh.{w, v} Y₀
  refine (cancel_mono (kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))))).1 ?_
  have h1 : trans Y₀ ℓ n ≫ kernel.ι (ℓ ^ n • 𝟙 (Gm Y₀)) = ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y₀)) :=
    kernel.lift_ι _ _ _
  have h2 : trans (schemeLift.{w, v}.obj Y₀) ℓ n ≫ kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) =
      ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) :=
    kernel.lift_ι _ _ _
  calc ((UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n) ≫ (liftMu.{w, v} Y₀ (ℓ ^ n)).hom) ≫
        kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀)))
      = (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n) ≫
          ((UnivEtaleSheaf.liftSh.{w, v} Y₀).map (kernel.ι (ℓ ^ n • 𝟙 (Gm Y₀))) ≫ (liftGm.{w, v} Y₀).hom) := by
        rw [Category.assoc, liftMu_hom_ι]
    _ = (UnivEtaleSheaf.liftSh.{w, v} Y₀).map (trans Y₀ ℓ n ≫ kernel.ι (ℓ ^ n • 𝟙 (Gm Y₀))) ≫
          (liftGm.{w, v} Y₀).hom := by rw [Functor.map_comp, Category.assoc]
    _ = ℓ • ((UnivEtaleSheaf.liftSh.{w, v} Y₀).map (kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm Y₀))) ≫ (liftGm.{w, v} Y₀).hom) := by
        rw [h1, Functor.map_nsmul, Preadditive.nsmul_comp]
    _ = ℓ • ((liftMu.{w, v} Y₀ (ℓ ^ (n + 1))).hom ≫ kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀)))) := by
        rw [liftMu_hom_ι]
    _ = (liftMu.{w, v} Y₀ (ℓ ^ (n + 1))).hom ≫ (ℓ • kernel.ι (ℓ ^ (n + 1) • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀)))) :=
        (Preadditive.comp_nsmul _ _ _).symm
    _ = ((liftMu.{w, v} Y₀ (ℓ ^ (n + 1))).hom ≫ trans (schemeLift.{w, v}.obj Y₀) ℓ n) ≫
          kernel.ι (ℓ ^ n • 𝟙 (Gm (schemeLift.{w, v}.obj Y₀))) := by
        rw [Category.assoc, h2]

/-- `extEquivLift` commutes with composition with a morphism of sheaves. -/
theorem extEquivLift_comp_mk₀ (X : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1})
    {F G : Sheaf (SheafHTransport.JU Y₀) AddCommGrpCat.{v + 1}} (f : F ⟶ G) (n : ℕ) (x : Ext.{v + 1} X F n) :
    UnivEtaleSheaf.extEquivLift.{w, v} Y₀ X G n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ X F n x).comp
        (Ext.mk₀ ((UnivEtaleSheaf.liftSh.{w, v} Y₀).map f)) (add_zero n) := by
  haveI := UnivEtaleSheaf.hasSheafify0w.{w, v} Y₀
  haveI := UnivSheafUlift.isGrothendieckAbelianBig.{w + 1, v + 1} (SheafHTransport.JU Y₀)
  simp only [UnivEtaleSheaf.extEquivLift, AddEquiv.trans_apply, UnivSubUlift.extEquivUl_apply]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have e1 := ExtTransport.extEquiv_apply (UnivEtaleSheaf.chain.{w, v} Y₀) n
    ((x.mapExactFunctor (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀))).comp
      (Ext.mk₀ ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).map f)) (add_zero n))
  have e2 := ExtTransport.extEquiv_apply (UnivEtaleSheaf.chain.{w, v} Y₀) n
    (x.mapExactFunctor (UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)))
  refine e1.trans ?_
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact congrArg (fun z => z.comp (Ext.mk₀ ((UnivEtaleSheaf.chain.{w, v} Y₀).functor.map
    ((UnivSheafUlift.ul.{w + 1} (SheafHTransport.JU Y₀)).map f))) (add_zero n)) e2.symm

end

end UnivKummerLift
