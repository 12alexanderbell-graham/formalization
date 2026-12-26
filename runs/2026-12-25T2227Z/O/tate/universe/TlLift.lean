import Closure.UnivPicLift

/-!
# Reader B's `H²(·, μ_{ℓⁿ})` and `Tl = H²(·, ℤ_ℓ(1))` along the universe lift (piece (u4))

Run 2026-12-25T2227Z. With `UnivPicLift.hMu` (`hE`, then `muOf eGm`):

* `precompIso`, `postcompIso` (general, any abelian category with `Ext`): composition with an isomorphism in degree 0
  as an additive equivalence of `Ext` groups;
* `hMuEquiv`: `hMu` as an additive equivalence; `hMu_trans`: it commutes with reader B's change of level `trans`
  (`UnivGmEll.muOf_trans`);
* `h2Equiv`: `H²(Y₀, μ_{ℓⁿ}) ≃ₗ[ℤ_ℓ] H²(L Y₀, μ_{ℓⁿ})` for reader B's `ℤ_ℓ`-module structure;
* **`mem_tl_iff`**: a family lies in reader B's `Tl Y₀ ℓ` iff its levelwise image lies in `Tl (L Y₀) ℓ`.

The equivalence `Tl Y₀ ℓ ≃ₗ[ℤ_ℓ] Tl (L Y₀) ℓ` itself (`LinearEquiv.ofSubmodules` with `mem_tl_iff`) is in
`TlEquiv_draft.lean`, NOT compiled: in this module it was killed for memory at the pin (8 GB); see the run record.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry Opposite FFUniv Abelian

attribute [-instance] UnivSheafUlift.hasLimitsBig UnivSheafUlift.hasColimitsBig UnivSheafUlift.preservesLimitsForgetBig
  UnivSheafUlift.preservesFilteredColimitsForgetBig UnivSheafUlift.hasSheafifyBig
  UnivSheafUlift.isGrothendieckAbelianBig UnivSheafUlift.preservesSheafificationUlift

set_option backward.isDefEq.respectTransparency.types false

namespace UnivTlLift

noncomputable section

/-! ## General: composition with an isomorphism in degree 0 -/

section General

universe t s

variable {C : Type t} [Category.{s} C] [Abelian C] [HasExt.{w} C]

/-- Precomposition with an isomorphism, as an additive equivalence of `Ext` groups. -/
def precompIso {A A' B : C} (e : A ≅ A') (n : ℕ) : Ext.{w} A' B n ≃+ Ext.{w} A B n where
  toFun y := (Ext.mk₀ e.hom).comp y (zero_add n)
  invFun y := (Ext.mk₀ e.inv).comp y (zero_add n)
  left_inv y := by
    simp only
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  right_inv y := by
    simp only
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  map_add' a b := by
    simp only [Ext.comp_add]

/-- Postcomposition with an isomorphism, as an additive equivalence of `Ext` groups. -/
def postcompIso {A B B' : C} (e : B ≅ B') (n : ℕ) : Ext.{w} A B n ≃+ Ext.{w} A B' n where
  toFun y := y.comp (Ext.mk₀ e.hom) (add_zero n)
  invFun y := y.comp (Ext.mk₀ e.inv) (add_zero n)
  left_inv y := by
    simp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  right_inv y := by
    simp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
  map_add' a b := by
    simp only [Ext.add_comp]

end General

/-! ## `hMu` as an equivalence, and the change of level -/

attribute [local instance] UnivGmLift.additive_liftSh UnivGmLift.preservesFiniteLimits_liftSh
  UnivGmLift.preservesFiniteColimits_liftSh

variable (Y₀ : Scheme.{v})

/-- `hMu` as an additive equivalence. -/
def hMuEquiv (N n : ℕ) : ReaderTateB.Hn Y₀ (ReaderTateB.mu Y₀ N) n ≃+
    ReaderTateB.Hn (schemeLift.{w, v}.obj Y₀) (ReaderTateB.mu (schemeLift.{w, v}.obj Y₀) N) n :=
  ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ n).trans (precompIso (UnivKappaLift.ell.{w, v} Y₀).symm n)).trans
    (postcompIso (UnivGmEll.muOf.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) N) n)

theorem hMuEquiv_apply (N n : ℕ) (x : ReaderTateB.Hn Y₀ (ReaderTateB.mu Y₀ N) n) :
    hMuEquiv.{w, v} Y₀ N n x = UnivPicLift.hMu.{w, v} Y₀ N n x := rfl

/-- **`hMu` commutes with reader B's change of level.** -/
theorem hMu_trans (ℓ n : ℕ) (a : ReaderTateB.Hn Y₀ (ReaderTateB.mu Y₀ (ℓ ^ (n + 1))) 2) :
    Sheaf.H.map (ReaderTateB.trans (schemeLift.{w, v}.obj Y₀) ℓ n) 2 (UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ (n + 1)) 2 a) =
      UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 (Sheaf.H.map (ReaderTateB.trans Y₀ ℓ n) 2 a) := by
  have ht := UnivGmEll.muOf_trans.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) ℓ n
  have hl := UnivKummerLift.extEquivLift_comp_mk₀.{w, v} Y₀ _ (ReaderTateB.trans Y₀ ℓ n) 2 a
  change (((Ext.mk₀ (UnivKappaLift.ell.{w, v} Y₀).inv).comp (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 a)
      (zero_add 2)).comp (Ext.mk₀ (UnivGmEll.muOf.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) (ℓ ^ (n + 1))).hom)
        (add_zero 2)).comp (Ext.mk₀ (ReaderTateB.trans (schemeLift.{w, v}.obj Y₀) ℓ n)) (add_zero 2) =
    ((Ext.mk₀ (UnivKappaLift.ell.{w, v} Y₀).inv).comp
      (UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 (a.comp (Ext.mk₀ (ReaderTateB.trans Y₀ ℓ n)) (add_zero 2)))
        (zero_add 2)).comp (Ext.mk₀ (UnivGmEll.muOf.{w, v} Y₀ (UnivGmEll.eGm.{w, v} Y₀) (ℓ ^ n)).hom) (add_zero 2)
  rw [hl]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact (congrArg (fun k => (Ext.mk₀ (UnivKappaLift.ell.{w, v} Y₀).inv).comp
    ((UnivEtaleSheaf.extEquivLift.{w, v} Y₀ _ _ 2 a).comp (Ext.mk₀ k) (add_zero 2)) (zero_add 2)) ht).symm


/-- `H²(Y₀, μ_{ℓⁿ}) ≃ₗ[ℤ_ℓ] H²(L Y₀, μ_{ℓⁿ})`. -/
def h2Equiv (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ReaderTateB.H2 Y₀ ℓ n ≃ₗ[ℤ_[ℓ]] ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n where
  toFun := UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2
  invFun := (hMuEquiv.{w, v} Y₀ (ℓ ^ n) 2).symm
  left_inv := (hMuEquiv.{w, v} Y₀ (ℓ ^ n) 2).left_inv
  right_inv := (hMuEquiv.{w, v} Y₀ (ℓ ^ n) 2).right_inv
  map_add' := (hMuEquiv.{w, v} Y₀ (ℓ ^ n) 2).map_add
  map_smul' := fun z x => by
    change hMuEquiv.{w, v} Y₀ (ℓ ^ n) 2 (z • x) = z • hMuEquiv.{w, v} Y₀ (ℓ ^ n) 2 x
    rw [ReaderTateB.smul_eq_val, ReaderTateB.smul_eq_val, map_nsmul]

theorem h2Equiv_apply (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (x : ReaderTateB.H2 Y₀ ℓ n) :
    h2Equiv.{w, v} Y₀ ℓ n x = UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 x := rfl

/-- Levelwise `h2Equiv`. -/
abbrev piEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ n, ReaderTateB.H2 Y₀ ℓ n) ≃ₗ[ℤ_[ℓ]] (∀ n, ReaderTateB.H2 (schemeLift.{w, v}.obj Y₀) ℓ n) :=
  LinearEquiv.piCongrRight fun n => h2Equiv.{w, v} Y₀ ℓ n

theorem mem_tl_iff (ℓ : ℕ) [Fact ℓ.Prime] (a : ∀ n, ReaderTateB.H2 Y₀ ℓ n) :
    a ∈ ReaderTateB.Tl Y₀ ℓ ↔ piEquiv.{w, v} Y₀ ℓ a ∈ ReaderTateB.Tl (schemeLift.{w, v}.obj Y₀) ℓ := by
  show (∀ n, Sheaf.H.map (ReaderTateB.trans Y₀ ℓ n) 2 (a (n + 1)) = a n) ↔
    ∀ n, Sheaf.H.map (ReaderTateB.trans (schemeLift.{w, v}.obj Y₀) ℓ n) 2
      (UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ (n + 1)) 2 (a (n + 1))) = UnivPicLift.hMu.{w, v} Y₀ (ℓ ^ n) 2 (a n)
  refine forall_congr' fun n => ?_
  rw [hMu_trans]
  exact (hMuEquiv.{w, v} Y₀ (ℓ ^ n) 2).injective.eq_iff.symm

end

end UnivTlLift
