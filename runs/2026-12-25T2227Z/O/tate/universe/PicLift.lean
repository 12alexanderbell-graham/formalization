import Closure.UnivGmMapLift

/-!
# Reader B's pullbacks of `H(𝔾_m)` and `H(μ_N)` along the universe lift (piece (u4))

Run 2026-12-25T2227Z. With `UnivGmMapLift.gmMap_lift`, `muMap_lift`:

* `hGm X n`, `hMu X N n`: `Hⁿ(X, 𝔾_m) → Hⁿ(L X, 𝔾_m)` and `Hⁿ(X, μ_N) → Hⁿ(L X, μ_N)` for reader B's sheaves:
  `UnivKappaLift.hE` (Ext along the lift, then `ell`), then `eGm`, resp. `muOf eGm`;
* **`pullH_gmMap_lift`**: reader B's `pullH g (gmMap g)` (the map of `picBar`, for `g = pullback.fst`) moves along
  the lift to reader B's `pullH (L g) (gmMap (L g))`;
* **`pullH_muMap_lift`**: the same for `pullH g (muMap g N)` (the map of `galLevel`, for `g = conj σ`).
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivPicLift

noncomputable section

attribute [local instance] UnivGmLift.additive_liftSh UnivGmLift.preservesFiniteLimits_liftSh
  UnivGmLift.preservesFiniteColimits_liftSh

/-- `Hⁿ(X, 𝔾_m)` along the lift: `hE`, then `eGm`. -/
def hGm (X : Scheme.{v}) (n : ℕ) (x : ReaderTateB.Hn X (ReaderTateB.Gm X) n) :
    ReaderTateB.Hn (schemeLift.{w, v}.obj X) (ReaderTateB.Gm (schemeLift.{w, v}.obj X)) n :=
  Sheaf.H.map (UnivGmEll.eGm.{w, v} X).hom n (UnivKappaLift.hE.{w, v} X _ n x)

/-- `Hⁿ(X, μ_N)` along the lift: `hE`, then `muOf eGm`. -/
def hMu (X : Scheme.{v}) (N n : ℕ) (x : ReaderTateB.Hn X (ReaderTateB.mu X N) n) :
    ReaderTateB.Hn (schemeLift.{w, v}.obj X) (ReaderTateB.mu (schemeLift.{w, v}.obj X) N) n :=
  Sheaf.H.map (UnivGmEll.muOf.{w, v} X (UnivGmEll.eGm.{w, v} X) N).hom n (UnivKappaLift.hE.{w, v} X _ n x)

variable {Y₀ Z₀ : Scheme.{v}} (g : Y₀ ⟶ Z₀)

/-- **`pullH g (gmMap g)` along the universe lift is `pullH (L g) (gmMap (L g))`.** -/
theorem pullH_gmMap_lift (n : ℕ) (x : ReaderTateB.Hn Z₀ (ReaderTateB.Gm Z₀) n) :
    hGm.{w, v} Y₀ n (ReaderTateB.pullH g (ReaderTateB.gmMap g) n x) =
      ReaderTateB.pullH (schemeLift.{w, v}.map g) (ReaderTateB.gmMap (schemeLift.{w, v}.map g)) n (hGm.{w, v} Z₀ n x) := by
  have h := ReaderTateB.pullH_natural (schemeLift.{w, v}.map g)
    ((UnivPullHLift.pullLiftB.{w, v} g).hom.app (ReaderTateB.Gm Z₀) ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map
      (ReaderTateB.gmMap g)) (ReaderTateB.gmMap (schemeLift.{w, v}.map g)) (UnivGmEll.eGm.{w, v} Z₀).hom
    (UnivGmEll.eGm.{w, v} Y₀).hom ((UnivGmMapLift.gmMap_lift.{w, v} g).trans (Category.assoc _ _ _).symm) n
    (UnivKappaLift.hE.{w, v} Z₀ _ n x)
  refine Eq.trans ?_ h.symm
  exact congrArg (Sheaf.H.map (UnivGmEll.eGm.{w, v} Y₀).hom n) (UnivKappaLift.pullH_lift.{w, v} g (ReaderTateB.gmMap g) n x)

/-- **`pullH g (muMap g N)` along the universe lift is `pullH (L g) (muMap (L g) N)`.** -/
theorem pullH_muMap_lift (N n : ℕ) (x : ReaderTateB.Hn Z₀ (ReaderTateB.mu Z₀ N) n) :
    hMu.{w, v} Y₀ N n (ReaderTateB.pullH g (ReaderTateB.muMap g N) n x) =
      ReaderTateB.pullH (schemeLift.{w, v}.map g) (ReaderTateB.muMap (schemeLift.{w, v}.map g) N) n
        (hMu.{w, v} Z₀ N n x) := by
  have h := ReaderTateB.pullH_natural (schemeLift.{w, v}.map g)
    ((UnivPullHLift.pullLiftB.{w, v} g).hom.app (ReaderTateB.mu Z₀ N) ≫ (UnivEtaleSheaf.liftSh.{w, v} Y₀).map
      (ReaderTateB.muMap g N)) (ReaderTateB.muMap (schemeLift.{w, v}.map g) N)
    (UnivGmEll.muOf.{w, v} Z₀ (UnivGmEll.eGm.{w, v} Z₀) N).hom
    (UnivGmEll.muOf.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) N).hom
    ((UnivGmMapLift.muMap_lift.{w, v} g N).trans (Category.assoc _ _ _).symm) n (UnivKappaLift.hE.{w, v} Z₀ _ n x)
  refine Eq.trans ?_ h.symm
  exact congrArg (Sheaf.H.map (UnivGmEll.muOf.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) N).hom n)
    (UnivKappaLift.pullH_lift.{w, v} g (ReaderTateB.muMap g N) n x)

/-- **The Kummer boundary along the universe lift, in `hGm`, `hMu`**: for `x ∈ H¹(Y₀, 𝔾_m)`, the lift of its Kummer
boundary in `H²(Y₀, μ_N)` is the Kummer boundary of the lift of `x` (reader B's `delta`, at any `Y₀`). -/
theorem extClass_lift (Y₀ : Scheme.{v}) (N : ℕ) (hS : (UnivKummerLift.kummer Y₀ N).ShortExact)
    (hS' : (UnivKummerLift.kummer (schemeLift.{w, v}.obj Y₀) N).ShortExact)
    (x : ReaderTateB.Hn Y₀ (ReaderTateB.Gm Y₀) 1) :
    hMu.{w, v} Y₀ N 2 (x.comp hS.extClass rfl) = (hGm.{w, v} Y₀ 1 x).comp hS'.extClass rfl := by
  have h := UnivGmEll.liftDelta_of.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) N hS hS' (UnivKappaLift.ell.{w, v} Y₀).inv x
  change ((Abelian.Ext.mk₀ (UnivKappaLift.ell.{w, v} Y₀).inv).comp
      (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 (x.comp hS.extClass rfl)) (zero_add 2)).comp
        (Abelian.Ext.mk₀ (UnivGmEll.muOf.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) N).hom) (add_zero 2) =
    (((Abelian.Ext.mk₀ (UnivKappaLift.ell.{w, v} Y₀).inv).comp (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 1 x)
      (zero_add 1)).comp (Abelian.Ext.mk₀ (UnivGmEll.eGm.{w, v} Y₀).hom) (add_zero 1)).comp hS'.extClass rfl
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero]
  exact h

end

end UnivPicLift
