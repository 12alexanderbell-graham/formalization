import Closure.FFCurveValEq
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base

/-!
# The closed points of an OpenAI `Base` are the places of its function field (general tool)

Run 2026-12-24T1627Z, places half of piece (v) of the curve-model route
(`runs/2026-12-24T1227Z/O/ffbsd/CURVE_ROUTE.md`). For an OpenAI `Base` `B` (a smooth projective geometrically
connected curve over a finite field), every closed point `v : B.V` gives the normalized discrete valuation `vval v` of
`B.K` of its stalk (a DVR); **`placeEquiv`**: this is a bijection from `B.V` onto the surjective valuations
`B.K → ℤᵐ⁰` (reader A's `Place`). Injectivity is the uniqueness half of the valuative criterion (`B.π` is separated),
surjectivity the existence half (`B.π` is proper) together with the fact that a DVR is not contained in a smaller
proper valuation ring of its fraction field (`val_eq_of_le`). **`placesTransport`** moves places along a ring
isomorphism of fields, so with `modelK` the places of a global function field `K` are the closed points of
`modelBase`.
-/

namespace FFCurveFin

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD IsLocalRing
open scoped WithZero

/-- Maps out of a stalk are determined by their composite with `fromSpecStalk`. -/
theorem fromSpecStalk_cancel {X : Scheme} (x : X) {L : CommRingCat} (ψ χ : X.presheaf.stalk x ⟶ L)
    (h : Spec.map ψ ≫ X.fromSpecStalk x = Spec.map χ ≫ X.fromSpecStalk x) : ψ = χ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have e1 : hU.fromSpecStalk hxU = Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec := rfl
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU, e1, ← Category.assoc,
    ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h
  have hU' : IsAffineOpen U := hU
  have : IsOpenImmersion hU'.fromSpec := hU'.isOpenImmersion_fromSpec
  have h2 := Spec.map_injective ((cancel_mono hU'.fromSpec).mp h)
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU'.isLocalization_stalk ⟨x, hxU⟩
  ext1
  exact IsLocalization.ringHom_ext (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    (congrArg CommRingCat.Hom.hom h2)

/-- Maps into an affine scheme are determined after composing with `Spec` of an injective ring map. -/
theorem spec_cancel {A L k : CommRingCat} (f : A ⟶ L) (hf : Function.Injective f.hom) (g h : Spec A ⟶ Spec k)
    (e : Spec.map f ≫ g = Spec.map f ≫ h) : g = h := by
  obtain ⟨g', rfl⟩ := Spec.map_surjective g
  obtain ⟨h', rfl⟩ := Spec.map_surjective h
  rw [← Spec.map_comp, ← Spec.map_comp] at e
  have e2 := Spec.map_injective e
  congr 1
  ext a
  exact hf (congrArg (fun φ : k ⟶ L => φ.hom a) e2)

variable (B : Base)

/-- **The valuation of `B.K` at a closed point**: the normalized valuation of the DVR `v.O`. -/
noncomputable def vval (v : B.V) : Valuation B.K ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal v.O).valuation B.K

theorem vval_surj (v : B.V) : Function.Surjective (vval B v) :=
  (IsDiscreteValuationRing.maximalIdeal v.O).valuation_surjective B.K

/-- The integers of `vval v` are the image of the stalk `v.O`. -/
theorem vval_le_one_iff (v : B.V) (a : B.K) :
    vval B v a ≤ 1 ↔ ∃ b : v.O, algebraMap v.O B.K b = a :=
  ⟨IsDiscreteValuationRing.exists_lift_of_le_one, by
    rintro ⟨b, rfl⟩; exact (IsDiscreteValuationRing.maximalIdeal v.O).valuation_le_one b⟩

/-- Every `ℤᵐ⁰`-valuation of `B.K` is trivial on the (finite) constants. -/
theorem val_const_le_one (w : Valuation B.K ℤᵐ⁰) (c : B.k) : w (B.const c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have : Fintype B.k := Fintype.ofFinite _
  have hN := FiniteField.pow_card_sub_one_eq_one c hc
  have h1 : w (B.const c) ^ (Fintype.card B.k - 1) = 1 := by
    rw [← Valuation.map_pow, ← map_pow, hN, map_one, map_one]
  have h0 : w (B.const c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using hc)
  have hN1 : Fintype.card B.k - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := B.k); omega
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, show (1 : ℤᵐ⁰) = WithZero.exp 0 from rfl] at h1
  rw [← WithZero.exp_log h0, show (1 : ℤᵐ⁰) = WithZero.exp 0 from rfl]
  have h2 := WithZero.exp_injective h1
  rw [WithZero.exp_le_exp]
  rw [nsmul_eq_mul] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (by exact_mod_cast h) hN1
  · exact h.le

/-- The constants as a map into the valuation ring of `w`. -/
noncomputable def constR (w : Valuation B.K ℤᵐ⁰) : B.k →+* w.valuationSubring :=
  B.const.codRestrict w.valuationSubring fun c => (Valuation.mem_valuationSubring_iff w _).mpr
    (val_const_le_one B w c)

theorem eta_pi : B.η.hom ≫ B.π = Spec.map (CommRingCat.ofHom B.const) :=
  (congrArg Scheme.pt.hom (Sp.pt_toRingHom (B.π.pt B.η))).symm

/-- **The valuative square of a valuation `w`**: `Spec B.K → B.X` (the generic point) over
`Spec w.valuationSubring → Spec B.k` (the constants). -/
noncomputable def sq (w : Valuation B.K ℤᵐ⁰) : ValuativeCommSq B.π where
  R := w.valuationSubring
  K := B.K
  i₁ := B.η.hom
  i₂ := Spec.map (CommRingCat.ofHom (constR B w))
  commSq := ⟨by
    rw [eta_pi, ← Spec.map_comp]
    rfl⟩

theorem eta_eq : (B.η.hom : Spec (CommRingCat.of B.K) ⟶ B.X) = B.X.fromSpecStalk (genericPoint B.X) := rfl

/-- `Spec B.K → Spec v.O → B.X` is the generic point. -/
theorem spec_alg_fromSpecStalk (v : B.V) :
    Spec.map (CommRingCat.ofHom (algebraMap v.O B.K)) ≫ B.X.fromSpecStalk v.x = B.η.hom := by
  rw [eta_eq]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec B.X).specializes trivial)

/-- The ring isomorphism of the stalk at `v` with the valuation ring of `vval v`. -/
noncomputable def eV (v : B.V) : B.X.presheaf.stalk v.x ⟶ CommRingCat.of (vval B v).valuationSubring :=
  CommRingCat.ofHom (IsDiscreteValuationRing.equivValuationSubring : v.O ≃+* (vval B v).valuationSubring).toRingHom

instance (v : B.V) : IsLocalHom (eV B v).hom :=
  ⟨fun a ha => (isLocalHom_equiv (IsDiscreteValuationRing.equivValuationSubring :
    v.O ≃+* (vval B v).valuationSubring)).map_nonunit a ha⟩

/-- `Spec` of the valuation ring of `vval v` into `B.X`, through the closed point `v`. -/
noncomputable def lmap (v : B.V) : Spec (CommRingCat.of (vval B v).valuationSubring) ⟶ B.X :=
  Spec.map (eV B v) ≫ B.X.fromSpecStalk v.x

set_option backward.isDefEq.respectTransparency false in
theorem lmap_closed (v : B.V) : lmap B v (closedPoint (vval B v).valuationSubring) = v.x := by
  rw [lmap, Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

theorem lmap_fac (v : B.V) :
    Spec.map (CommRingCat.ofHom (algebraMap (vval B v).valuationSubring B.K)) ≫ lmap B v = B.η.hom := by
  have he : eV B v ≫ CommRingCat.ofHom (algebraMap (vval B v).valuationSubring B.K) =
      CommRingCat.ofHom (algebraMap v.O B.K) := rfl
  rw [lmap, ← Category.assoc, ← Spec.map_comp, he]
  exact spec_alg_fromSpecStalk B v

/-- The lift of the square of `vval v` through the closed point `v`. -/
noncomputable def liftOf (v : B.V) (w : Valuation B.K ℤᵐ⁰) (hw : vval B v = w) : (sq B w).commSq.LiftStruct := by
  subst hw
  exact ⟨lmap B v, lmap_fac B v, spec_cancel (CommRingCat.ofHom (algebraMap (vval B v).valuationSubring B.K))
    Subtype.val_injective _ _ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B.π) (lmap_fac B v)).trans (sq B (vval B v)).commSq.w))⟩

theorem liftOf_closed (v : B.V) (w : Valuation B.K ℤᵐ⁰) (hw : vval B v = w) :
    (liftOf B v w hw).l (closedPoint (sq B w).R) = v.x := by
  subst hw
  exact lmap_closed B v

/-- **Distinct closed points give distinct valuations** (uniqueness half of the valuative criterion). -/
theorem vval_injective : Function.Injective (vval B) := by
  intro v v' h
  have hU := IsSeparated.valuativeCriterion B.π (sq B (vval B v))
  have := Subsingleton.elim (liftOf B v (vval B v) rfl) (liftOf B v' (vval B v) h.symm)
  have h2 := congrArg (fun L : (sq B (vval B v)).commSq.LiftStruct => L.l (closedPoint (sq B (vval B v)).R)) this
  simp only [liftOf_closed] at h2
  exact Base.V.ext h2

theorem existence : ValuativeCriterion.Existence B.π := by
  have h : (@UniversallyClosed) B.π := inferInstanceAs (UniversallyClosed B.π)
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  exact h.1

set_option backward.isDefEq.respectTransparency false in
/-- **Every surjective `ℤᵐ⁰`-valuation of `B.K` is the valuation of a closed point** (existence half of the
valuative criterion, and a DVR has no proper overring but its fraction field). -/
theorem vval_surjective (w : Valuation B.K ℤᵐ⁰) (hw : Function.Surjective w) : ∃ v : B.V, vval B v = w := by
  obtain ⟨⟨l, hl1, -⟩⟩ := existence B (sq B w)
  let R := w.valuationSubring
  set x := l (closedPoint R)
  let φ := Scheme.stalkClosedPointTo l
  have hl := Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  -- `O_x → R → B.K` is the canonical map
  have hφ : φ ≫ CommRingCat.ofHom (algebraMap R B.K) =
      B.X.presheaf.stalkSpecializes ((genericPoint_spec B.X).specializes trivial : genericPoint B.X ⤳ x) := by
    apply fromSpecStalk_cancel x
    refine ((congrArg (· ≫ B.X.fromSpecStalk x) (Spec.map_comp _ _)).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (Spec.map (CommRingCat.ofHom (algebraMap R B.K)) ≫ ·) hl).trans ?_
    exact hl1.trans (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _).symm
  -- a closed point `y` in the closure of `x`
  obtain ⟨y, hy, hyc⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := ({x} : Set B.X)))
    ⟨x, subset_closure rfl⟩
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  let v : B.V := ⟨y, hyc⟩
  refine ⟨v, val_eq_of_le (vval B v) w (vval_surj B v) hw fun a ha => ?_⟩
  obtain ⟨b, rfl⟩ := (vval_le_one_iff B v a).mp ha
  have hφ' : ∀ c, algebraMap R B.K (φ.hom c) =
      (B.X.presheaf.stalkSpecializes ((genericPoint_spec B.X).specializes trivial : genericPoint B.X ⤳ x)).hom c :=
    fun c => congrArg (fun f => f.hom c) hφ
  have hcomp := TopCat.Presheaf.stalkSpecializes_comp B.X.presheaf
    ((genericPoint_spec B.X).specializes trivial : genericPoint B.X ⤳ x) hxy
  have key : algebraMap v.O B.K b =
      algebraMap R B.K (φ.hom (B.X.presheaf.stalkSpecializes hxy |>.hom b)) := by
    rw [hφ']
    exact (congrArg (fun f => f.hom b) hcomp).symm
  rw [key]
  exact (Valuation.mem_valuationSubring_iff w _).mp (φ.hom _).2

/-- **The closed points of `B` are the places of `B.K`**: `v ↦ vval v` is a bijection onto the surjective
`ℤᵐ⁰`-valuations (reader A's `Place B.K`). -/
noncomputable def placeEquiv : B.V ≃ {w : Valuation B.K ℤᵐ⁰ // Function.Surjective w} :=
  Equiv.ofBijective (fun v => ⟨vval B v, vval_surj B v⟩)
    ⟨fun _ _ h => vval_injective B (congrArg Subtype.val h),
     fun w => let ⟨v, hv⟩ := vval_surjective B w.1 w.2; ⟨v, Subtype.ext hv⟩⟩

theorem placeEquiv_apply (v : B.V) : (placeEquiv B v).1 = vval B v := rfl

/-- **Places move along a ring isomorphism of fields.** -/
noncomputable def placesTransport {L K : Type*} [Field L] [Field K] (e : L ≃+* K) :
    {w : Valuation K ℤᵐ⁰ // Function.Surjective w} ≃ {w : Valuation L ℤᵐ⁰ // Function.Surjective w} where
  toFun w := ⟨w.1.comap e.toRingHom, w.2.comp e.surjective⟩
  invFun w := ⟨w.1.comap e.symm.toRingHom, w.2.comp e.symm.surjective⟩
  left_inv w := Subtype.ext (Valuation.ext fun a => by simp)
  right_inv w := Subtype.ext (Valuation.ext fun a => by simp)

theorem placesTransport_apply {L K : Type*} [Field L] [Field K] (e : L ≃+* K)
    (w : {w : Valuation K ℤᵐ⁰ // Function.Surjective w}) (a : L) :
    (placesTransport e w).1 a = w.1 (e a) := rfl

end FFCurveFin
