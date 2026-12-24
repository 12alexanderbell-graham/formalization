import Closure.FFBSDKummerSemi
import Closure.FFBSDKappa

/-!
# O176 FunctionFieldBSD: a Galois-equivariant isomorphism `Hom(V_ℓ A, ℚ_ℓ) ≅ H¹`, contragredient action

Run 2026-12-24T0827Z. OpenAI's local factor (`IsLocalPoly`) is a determinant on `H A Kv ℓ` (étale `H¹` of `A` over
`bar K Kv`) under `LocalPoly.act A ℓ σ = pullQ (LocalPoly.semi A σ)`; reader B's is a determinant on `Dual V_ℓ A` under
the contragredient action `λ ↦ λ ∘ ρ(σ)⁻¹`. This module gives a linear isomorphism `kappaEquiv` between the two that
carries the contragredient action of the point action to `act σ`, for EVERY `σ : Gal Kv` (no Frobenius or inertia
hypothesis), every abelian variety over every field `K` and every `ℓ` invertible in `K`.

* `tw σ`: OpenAI's twist (`AGp.Cart.twist`) of the base change `A ×_K bar K Kv` by `σ`; `tw_alg = semi`: its scheme
  map IS OpenAI's `LocalPoly.semi A σ`.
* `conj σ`: the action of `σ` on the rational points of the base change, `(tw σ).reverse.liftRat`;
  `liftRat_conj`: `(tw σ).liftRat (conj σ y) = y`; `cart_conj`: on `A`'s points over `bar K Kv` it is OpenAI's
  `A.map` along `σ⁻¹`.
* `kappa_semi`: `κ (χ ∘ conj σ) = act σ (κ χ)`, through the general `FFBSDKummerSemi.rational_semi`.
* `kappaEquiv`, `kappaEquiv_act`: the isomorphism (injective by `Deck.cl_inj`, onto by `FFBSDKappa.finrank_eq`).
* `map_dualInv`: it carries the inertia invariants of the dual Tate module (`dualInv`, OpenAI's `inertia` predicate)
  onto OpenAI's `invSpace`; **`isLocalPoly_iff`**: OpenAI's `IsLocalPoly A Kv q P` is equivalent to the same
  determinant condition on `Hom(V_ℓ A(bar K Kv), ℚ_ℓ)^I` under the contragredient action, with no étale cohomology left.
-/

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Deep Et
open OAI.AlgebraicGeometry.FunctionFieldBSD Module

noncomputable section

namespace FFBSDEquiv

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv] (A : AGp (Sp K)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- `Spec (bar K Kv) → Spec K`. -/
abbrev u (K Kv : Type) [Field K] [Field Kv] [Algebra K Kv] : Sp (LocalPoly.bar K Kv) ⟶ Sp K :=
  Sp.map (algebraMap K (LocalPoly.bar K Kv))

/-- `σ` acting on `Spec (bar K Kv)`. -/
abbrev sg (σ : LocalPoly.Gal Kv) : Sp (LocalPoly.bar K Kv) ⟶ Sp (LocalPoly.bar K Kv) :=
  Sp.map (LocalPoly.onBar K σ).toRingEquiv.toRingHom

theorem sg_u (σ : LocalPoly.Gal Kv) : sg σ ≫ u K Kv = u K Kv := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext (LocalPoly.onBar K σ).commutes)

instance (σ : LocalPoly.Gal Kv) : IsIso (sg (K := K) σ) :=
  ⟨Sp.map (LocalPoly.onBar K σ).symm.toRingEquiv.toRingHom, by
    rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg Sp.map (RingHom.ext fun x => by simp), by
    rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg Sp.map (RingHom.ext fun x => by simp)⟩

/-- OpenAI's twist of the base change by `σ`. -/
def tw (σ : LocalPoly.Gal Kv) : AGp.Cart (sg σ) (FFBSDKappa.G A Kv) (FFBSDKappa.G A Kv) :=
  (A.cart (u K Kv)).twist (sg σ) (sg_u σ)

/-- **The twist's scheme map is OpenAI's `LocalPoly.semi`.** -/
theorem tw_alg (σ : LocalPoly.Gal Kv) : (tw A σ).alg.hom = LocalPoly.semi A σ := by
  have h1 : (tw A σ).alg.hom ≫ (A.cart (u K Kv)).alg.hom = (A.cart (u K Kv)).alg.hom :=
    AGp.Cart.twist_alg_hom _ _ _
  have h2 := (tw A σ).alg.pb.w
  apply pullback.hom_ext
  · change _ ≫ pullback.fst _ _ = _ ≫ pullback.fst _ _
    refine h1.trans ?_
    unfold LocalPoly.semi pullback.map
    exact ((pullback.lift_fst ..).trans (Category.comp_id _)).symm
  · change _ ≫ pullback.snd _ _ = _ ≫ pullback.snd _ _
    refine h2.trans ?_
    unfold LocalPoly.semi pullback.map
    exact (pullback.lift_snd ..).symm

/-- Multiplication by `n` commutes with the base-change arrow. -/
theorem comm_natCast (n : ℕ) :
    (A.cart (u K Kv)).Comm (A.cart (u K Kv)) (n : (FFBSDKappa.G A Kv).End) (n : A.End) := by
  induction n with
  | zero => simpa using AGp.Cart.comm_zero (A.cart (u K Kv)) (A.cart (u K Kv))
  | succ n ih =>
    have h := ih.add (AGp.Cart.comm_id (A.cart (u K Kv)))
    rw [Nat.cast_succ, Nat.cast_succ]
    exact h

theorem hp (σ : LocalPoly.Gal Kv) (n : ℕ) :
    (n : (FFBSDKappa.G A Kv).End).alg.hom ≫ LocalPoly.semi A σ =
      LocalPoly.semi A σ ≫ (n : (FFBSDKappa.G A Kv).End).alg.hom := by
  rw [← tw_alg]
  exact ((comm_natCast A n).twist (sg σ) (sg_u σ)).alg.eq

/-- The action of `σ` on rational points of the base change. -/
def conj (σ : LocalPoly.Gal Kv) : (FFBSDKappa.G A Kv).ratPt →+ (FFBSDKappa.G A Kv).ratPt :=
  (tw A σ).reverse.liftRat

theorem liftRat_conj (σ : LocalPoly.Gal Kv) (y) : (tw A σ).liftRat (conj A σ y) = y := by
  have h := congrArg (fun c => c.liftRat y) (tw A σ).comp_reverse
  simp only [AGp.Cart.cast_liftRat, AGp.Cart.comp_liftRat, AGp.Cart.id_liftRat] at h
  exact h

theorem hf (σ : LocalPoly.Gal Kv) (y) :
    ((FFBSDKappa.G A Kv).ratTranslation y).hom ≫ LocalPoly.semi A σ =
      LocalPoly.semi A σ ≫ ((FFBSDKappa.G A Kv).ratTranslation (conj A σ y)).hom := by
  rw [← tw_alg]
  have := AGp.Cart.comm_ratTranslation (tw A σ) (conj A σ y)
  rwa [liftRat_conj] at this

/-- The rebuilt Kummer map for `A` over `bar K Kv` (same construction as OpenAI's `Kummer.rational`). -/
def kap (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ) →ₗ[ℚ_[ℓ]] LocalPoly.H A Kv ℓ :=
  FFBSDKummerSemi.rational (FFBSDKappa.nonzero (Kv := Kv) ℓ hℓ) (a.toGood.of_cart (A.cart (u K Kv)))

/-- **Galois equivariance of the Kummer map, every `σ`**: `κ (χ ∘ conj σ) = act σ (κ χ)`. -/
theorem kappa_semi (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) (σ : LocalPoly.Gal Kv)
    (χ : Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ)) :
    kap A ℓ a hℓ ((Tate.map ℓ (conj A σ)).dualMap χ) = LocalPoly.act A ℓ σ (kap A ℓ a hℓ χ) :=
  FFBSDKummerSemi.rational_semi (FFBSDKappa.nonzero (Kv := Kv) ℓ hℓ) (a.toGood.of_cart (A.cart (u K Kv)))
    (a.toGood.of_cart (A.cart (u K Kv))) (LocalPoly.semi A σ) (conj A σ) (hp A σ) (hf A σ) χ

end FFBSDEquiv

namespace FFBSDEquiv

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv] (A : AGp (Sp K)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The rebuilt Kummer map is bijective (injective by `Deck.cl_inj`; dimensions by `FFBSDKappa.finrank_eq`). -/
theorem kap_bijective (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) : Function.Bijective (kap (Kv := Kv) A ℓ a hℓ) := by
  have := AGp.DualTheory.functionBSD
  have : Module.Finite ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ) :=
    LocalPoly.ab_finite _ ℓ (a.of_cart (A.cart (Sp.map (algebraMap K (LocalPoly.bar K Kv)))))
  have : Module.Finite ℚ_[ℓ] (Et.cohomQ (FFBSDKappa.G A Kv).alg.X ℓ 1) := LocalPoly.finiteH Kv ℓ a hℓ
  have inj := FFBSDKummerSemi.rational_inj (FFBSDKappa.nonzero (Kv := Kv) ℓ hℓ)
    (a.toGood.of_cart (A.cart (u K Kv)))
  refine ⟨inj, ?_⟩
  have hd : finrank ℚ_[ℓ] (Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ)) =
      finrank ℚ_[ℓ] (Et.cohomQ (FFBSDKappa.G A Kv).alg.X ℓ 1) :=
    (Subspace.dual_finrank_eq).trans (FFBSDKappa.finrank_eq A ℓ a hℓ)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj

/-- **`Hom(V_ℓ A(bar K Kv), ℚ_ℓ) ≃ H¹`**, OpenAI's `H A Kv ℓ`. -/
def kappaEquiv (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ) ≃ₗ[ℚ_[ℓ]] LocalPoly.H A Kv ℓ :=
  LinearEquiv.ofBijective (kap (Kv := Kv) A ℓ a hℓ) (kap_bijective A ℓ a hℓ)

/-- **The isomorphism carries `χ ↦ χ ∘ conj σ` to OpenAI's Galois action `act σ`, for every `σ : Gal Kv`.** -/
theorem kappaEquiv_act (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) (σ : LocalPoly.Gal Kv)
    (χ : Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ)) :
    kappaEquiv (Kv := Kv) A ℓ a hℓ ((Tate.map ℓ (conj A σ)).dualMap χ) =
      LocalPoly.act A ℓ σ (kappaEquiv A ℓ a hℓ χ) :=
  kappa_semi A ℓ a hℓ σ χ

end FFBSDEquiv

namespace FFBSDEquiv

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv] (A : AGp (Sp K))

theorem bar_stable (σ : LocalPoly.Gal Kv) :
    (Sp.pt (algebraMap K (LocalPoly.bar K Kv))).map (LocalPoly.onBar K σ).toRingEquiv.toRingHom =
      Sp.pt (algebraMap K (LocalPoly.bar K Kv)) := by
  rw [Sp.pt_map]
  exact congrArg _ (RingHom.ext (LocalPoly.onBar K σ).commutes)

/-- **What `conj σ` is on `A`'s points over `bar K Kv`**: OpenAI's point map `A.map` along `σ` carries the point of
`conj σ y` to the point of `y`; so `conj σ` is the action of `σ⁻¹` on `A(bar K Kv)` (OpenAI's `onPoints` identifies the
rational points of the base change with `A(bar K Kv)`), and `χ ↦ χ ∘ conj σ` is the contragredient `λ ↦ λ ∘ ρ(σ)⁻¹`
of the point action `ρ(σ) = A.map σ`. -/
theorem cart_conj (σ : LocalPoly.Gal Kv) (y : (FFBSDKappa.G A Kv).ratPt) :
    FFPoly.onPoints (A.cart (u K Kv)) y =
      A.map (LocalPoly.onBar K σ).toRingEquiv.toRingHom (bar_stable σ)
        (FFPoly.onPoints (A.cart (u K Kv)) (conj A σ y)) := by
  have h0 : (tw A σ).pt rfl y = (FFBSDKappa.G A Kv).ratMap _ (conj A σ y) := by
    conv_lhs => rw [← liftRat_conj A σ y]
    exact AGp.Cart.pt_liftRat _ rfl _
  have h1 := congrArg AGp.pt.val h0
  rw [AGp.Cart.pt_val, AGp.val_ratMap] at h1
  have h2 : (tw A σ).alg.hom ≫ (A.cart (u K Kv)).alg.hom = (A.cart (u K Kv)).alg.hom :=
    AGp.Cart.twist_alg_hom _ _ _
  apply AGp.pt.ext
  rw [AGp.val_map]
  change (A.cart (u K Kv)).alg.hom.pt y.val = ((A.cart (u K Kv)).alg.hom.pt (conj A σ y).val).map _
  have h3 : (A.cart (u K Kv)).alg.hom.pt y.val =
      (A.cart (u K Kv)).alg.hom.pt ((tw A σ).alg.hom.pt y.val) := by
    rw [← Scheme.pt.pt_comp, h2]
  rw [h3, h1, Scheme.pt.pt_map]
  congr 1
  simp [sg]

end FFBSDEquiv

namespace FFBSDEquiv

variable {K Kv : Type} [Field K] [Field Kv] [Algebra K Kv] (A : AGp (Sp K)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The contragredient point action `χ ↦ χ ∘ conj σ` on `Hom(V_ℓ A(bar K Kv), ℚ_ℓ)`. -/
abbrev contra (σ : LocalPoly.Gal Kv) :
    Module.End ℚ_[ℓ] (Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ)) :=
  (Tate.map ℓ (conj A σ)).dualMap

/-- Inertia invariants of the contragredient action (OpenAI's `inertia` predicate on `Gal Kv`). -/
def dualInv : Submodule ℚ_[ℓ] (Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G A Kv).ratPt ℓ)) where
  carrier := {χ | ∀ σ, LocalPoly.inertia σ → contra A ℓ σ χ = χ}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy σ h := by rw [map_add, hx σ h, hy σ h]
  smul_mem' c _ hx σ h := by rw [map_smul, hx σ h]

theorem mem_invSpace_iff (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) (χ) :
    kappaEquiv (Kv := Kv) A ℓ a hℓ χ ∈ LocalPoly.invSpace A Kv ℓ ↔ χ ∈ dualInv A ℓ := by
  constructor
  · intro h σ hσ
    apply (kappaEquiv (Kv := Kv) A ℓ a hℓ).injective
    rw [kappaEquiv_act]
    exact h σ hσ
  · intro h σ hσ
    rw [← kappaEquiv_act, h σ hσ]

/-- **Under `kappaEquiv`, OpenAI's inertia invariants of `H¹` are the inertia invariants of the dual Tate module.** -/
theorem map_dualInv (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) :
    (dualInv A ℓ).map (kappaEquiv (Kv := Kv) A ℓ a hℓ).toLinearMap = LocalPoly.invSpace A Kv ℓ := by
  ext y
  obtain ⟨χ, rfl⟩ := (kappaEquiv (Kv := Kv) A ℓ a hℓ).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_invSpace_iff]

/-- The restriction of `kappaEquiv` to the invariants. -/
def invEquiv (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) : dualInv (Kv := Kv) A ℓ ≃ₗ[ℚ_[ℓ]] LocalPoly.invSpace A Kv ℓ :=
  ((kappaEquiv (Kv := Kv) A ℓ a hℓ).submoduleMap (dualInv A ℓ)).trans
    (LinearEquiv.ofEq _ _ (map_dualInv A ℓ a hℓ))

theorem invEquiv_val (a : A.AbVar) (hℓ : (ℓ : K) ≠ 0) (x : dualInv (Kv := Kv) A ℓ) :
    (invEquiv (Kv := Kv) A ℓ a hℓ x).val = kappaEquiv (Kv := Kv) A ℓ a hℓ x.val := rfl

/-- **OpenAI's local factor restated on `Hom(V_ℓ A(bar K Kv), ℚ_ℓ)` with the contragredient action**: no étale
cohomology on the right-hand side. For an abelian variety `A` over any field `K` and any `K`-algebra field `Kv`. -/
theorem isLocalPoly_iff (a : A.AbVar) (q : ℕ) (P : Polynomial ℚ) :
    IsLocalPoly A Kv q P ↔
      (∃ σ : LocalPoly.Gal Kv, LocalPoly.geomFrob q σ) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (_ : (ℓ : K) ≠ 0) (σ : LocalPoly.Gal Kv), LocalPoly.geomFrob q σ →
        ∃ hs : ∀ χ ∈ dualInv (Kv := Kv) A ℓ, contra A ℓ σ χ ∈ dualInv A ℓ,
          ∀ T : ℚ_[ℓ], (P.map (algebraMap ℚ ℚ_[ℓ])).eval T =
            LinearMap.det (1 - (T/(q:ℚ_[ℓ])) • (contra A ℓ σ).restrict hs) := by
  have stab : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (σ : LocalPoly.Gal Kv),
      (∀ x ∈ LocalPoly.invSpace A Kv ℓ, LocalPoly.act A ℓ σ x ∈ LocalPoly.invSpace A Kv ℓ) ↔
        (∀ χ ∈ dualInv (Kv := Kv) A ℓ, contra A ℓ σ χ ∈ dualInv A ℓ) := by
    intro ℓ _ hℓ σ
    constructor
    · intro h χ hχ
      rw [← mem_invSpace_iff A ℓ a hℓ, kappaEquiv_act]
      exact h _ ((mem_invSpace_iff A ℓ a hℓ χ).mpr hχ)
    · intro h y hy
      obtain ⟨χ, rfl⟩ := (kappaEquiv (Kv := Kv) A ℓ a hℓ).surjective y
      rw [← kappaEquiv_act, mem_invSpace_iff]
      exact h _ ((mem_invSpace_iff A ℓ a hℓ χ).mp hy)
  have det : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (σ : LocalPoly.Gal Kv)
      (hs : ∀ χ ∈ dualInv (Kv := Kv) A ℓ, contra A ℓ σ χ ∈ dualInv A ℓ)
      (hs' : ∀ x ∈ LocalPoly.invSpace A Kv ℓ, LocalPoly.act A ℓ σ x ∈ LocalPoly.invSpace A Kv ℓ)
      (c : ℚ_[ℓ]),
      LinearMap.det (1 - c • (LocalPoly.act A ℓ σ).restrict hs') =
        LinearMap.det (1 - c • (contra A ℓ σ).restrict hs) := by
    intro ℓ _ hℓ σ hs hs' c
    let e := invEquiv (Kv := Kv) A ℓ a hℓ
    have h : (1 - c • (LocalPoly.act A ℓ σ).restrict hs') =
        e.toLinearMap ∘ₗ (1 - c • (contra A ℓ σ).restrict hs) ∘ₗ e.symm.toLinearMap := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      apply Subtype.ext
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.coe_sub, Submodule.coe_smul,
        LinearMap.coe_restrict_apply, map_sub, map_smul]
      rw [show ((e ((contra A ℓ σ).restrict hs x)) : LocalPoly.H A Kv ℓ) = LocalPoly.act A ℓ σ (e x) from
        kappaEquiv_act A ℓ a hℓ σ x.val]
    rw [h, LinearMap.det_conj]
  constructor
  · rintro ⟨hg, -, hd⟩
    refine ⟨hg, fun ℓ _ hℓ σ hσ => ?_⟩
    obtain ⟨hs', hP⟩ := hd ℓ hℓ σ hσ
    have hs := (stab ℓ hℓ σ).mp hs'
    exact ⟨hs, fun T => (hP T).trans (det ℓ hℓ σ hs hs' _)⟩
  · rintro ⟨hg, hd⟩
    refine ⟨hg, fun ℓ _ hℓ => LocalPoly.finiteH Kv ℓ a hℓ, fun ℓ _ hℓ σ hσ => ?_⟩
    obtain ⟨hs, hP⟩ := hd ℓ hℓ σ hσ
    have hs' := (stab ℓ hℓ σ).mpr hs
    exact ⟨hs', fun T => (hP T).trans (det ℓ hℓ σ hs hs' _).symm⟩

end FFBSDEquiv
