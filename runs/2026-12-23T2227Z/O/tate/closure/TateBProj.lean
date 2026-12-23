import Readings.TateB
import OAI.ArithmeticGeometry.FunctionField.LineBundles

/-!
# O176 TateDivisorsSurface, reader B, piece (d)(a): reader B's projectivity gives OpenAI's `Projective`
(run 2026-12-23T2227Z; general tool: `Proj R[x] ⟶ Spec R ⨯ Proj ℤ[x]` is a closed immersion, any ring `R`)

Reader B: `IsProjectiveOver f` := a closed immersion `i : X ⟶ ℙⁿ_k = Proj k[x₀..xₙ]` (Mathlib's `Proj`) with
`i ≫ PPstr = f`. OpenAI (`OAI.ArithmeticGeometry.FunctionField.Projective`): some finite `ι` and
`g : X ⟶ Proj ℤ[x_ι]` with `prod.lift f g` a closed immersion into `Spec k ⨯ Proj ℤ[x_ι]`.

General fact proved here, over any commutative ring `R` and finite `ι`: with `g := Proj.map` of the graded map
`ℤ[x] → R[x]` (Mathlib's functoriality of `Proj`, `Proj.map`), `h := prod.lift str g : Proj R[x] ⟶ Spec R ⨯ Proj ℤ[x]`
is a closed immersion (`isClosedImmersion_h`). Proof, chart by chart: over the affine opens
`U i = Spec R ⨯ D₊(xᵢ)` (covering, since the `xᵢ` generate the irrelevant ideal) the preimage is `D₊(xᵢ)` of
`Proj R[x]`, affine, and the ring map `Γ(U i) → Γ(D₊(xᵢ)) ≅ R[x]_(xᵢ)` is surjective: its image contains the constants
(through `Spec R`) and the image of `ℤ[x]_(xᵢ)` (through `Proj ℤ[x]`), which generate `R[x]_(xᵢ)` as a ring
(`generated`, from Mathlib's `Away.adjoin_mk_prod_pow_eq_top`). Then `prod.lift f (i ≫ g) = i ≫ h`
(`projective_of`).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite MvPolynomial HomogeneousLocalization

set_option backward.isDefEq.respectTransparency.types false

namespace TateBProj

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ι : Type) (R : Type) [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι

/-- Over any ring, the variables generate `R[x_ι]` over its degree-0 part. -/
theorem adjoin_X : Algebra.adjoin (𝒜 R 0) (Set.range (X : ι → MvPolynomial ι R)) = ⊤ := by
  refine top_le_iff.mp ?_
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (⟨C a, isHomogeneous_C ι a⟩ : 𝒜 R 0)
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem iSup_basicOpen : ⨆ i, Proj.basicOpen (𝒜 R) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, isHomogeneous_X R i⟩) (adjoin_X ι R)

/-- Change of coefficients `ℤ[x] → R[x]` as a graded ring hom. -/
def φ : 𝒜 ℤ →+*ᵍ 𝒜 R where
  toRingHom := MvPolynomial.map (Int.castRingHom R)
  map_mem hx := (mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp hx).map (Int.castRingHom R))

theorem X_mem_irrelevant (S : Type) [CommRing S] (i : ι) :
    X i ∈ (HomogeneousIdeal.irrelevant (𝒜 S)).toIdeal := by
  show X i ∈ HomogeneousIdeal.irrelevant (𝒜 S)
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne (𝒜 S) (isHomogeneous_X S i) one_ne_zero]

/-- An element of the irrelevant ideal (no constant term) lies in the ideal of the variables. -/
theorem irrelevant_le_span (p : MvPolynomial ι R)
    (hp : p ∈ (HomogeneousIdeal.irrelevant (𝒜 R)).toIdeal) :
    p ∈ Ideal.span (Set.range (X : ι → MvPolynomial ι R)) := by
  have hp' : p ∈ HomogeneousIdeal.irrelevant (𝒜 R) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hp'
  have hc : homogeneousComponent 0 p = 0 := by
    rw [← decomposition.decompose'_apply]; exact hp'
  rw [homogeneousComponent_zero, C_eq_zero] at hc
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hm) hc
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨i, Set.mem_univ _, hi⟩

theorem irrelevant_map : HomogeneousIdeal.irrelevant (𝒜 R) ≤ (HomogeneousIdeal.irrelevant (𝒜 ℤ)).map (φ ι R) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  intro p hp
  refine (Ideal.span_le.mpr ?_) (irrelevant_le_span ι R p hp)
  rintro _ ⟨i, rfl⟩
  have e : (φ ι R) (X i) = X i := map_X _ _
  rw [← e]
  exact Ideal.mem_map_of_mem _ (X_mem_irrelevant ι ℤ i)

/-- The map `Proj R[x] → Proj ℤ[x]` induced by `ℤ → R`. -/
def g : Proj (𝒜 R) ⟶ Proj (𝒜 ℤ) := Proj.map (φ ι R) (irrelevant_map ι R)

theorem X_deg (S : Type) [CommRing S] (i : ι) : (X i : MvPolynomial ι S) ∈ 𝒜 S 1 := isHomogeneous_X S i

/-! ## The closed immersion `Proj R[x] → Spec R × Proj ℤ[x]` -/

/-- The structure morphism `Proj R[x] → Spec R` (reader B's `PPstr` for `R = k`, `ι = Fin (n+1)`). -/
def str : Proj (𝒜 R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (𝒜 R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 R 0)))

/-- The comparison morphism. -/
def h : Proj (𝒜 R) ⟶ Spec (.of R) ⨯ Proj (𝒜 ℤ) := prod.lift (str ι R) (g ι R)

instance isAffineHom_snd : IsAffineHom (prod.snd : Spec (.of R) ⨯ Proj (𝒜 ℤ) ⟶ _) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasBinaryProduct' _ _) inferInstance

/-- The second projection. -/
abbrev sn : Spec (.of R) ⨯ Proj (𝒜 ℤ) ⟶ Proj (𝒜 ℤ) := prod.snd

/-- The affine opens `Spec R × D₊(xᵢ)` of the target. -/
def U (i : ι) : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).affineOpens :=
  ⟨sn ι R ⁻¹ᵁ Proj.basicOpen (𝒜 ℤ) (X i),
    (Proj.isAffineOpen_basicOpen (𝒜 ℤ) (X i) (X_deg ι ℤ i) one_pos).preimage _⟩

theorem iSup_U : ⨆ i, ((U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).affineOpens) :
    (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) = ⊤ := by
  change ⨆ i, sn ι R ⁻¹ᵁ Proj.basicOpen (𝒜 ℤ) (X i) = ⊤
  rw [← Scheme.Hom.preimage_iSup, iSup_basicOpen, Scheme.Hom.preimage_top]

theorem preimage_U (i : ι) :
    h ι R ⁻¹ᵁ (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) =
      Proj.basicOpen (𝒜 R) ((φ ι R) (X i)) := by
  show h ι R ⁻¹ᵁ (sn ι R ⁻¹ᵁ Proj.basicOpen (𝒜 ℤ) (X i)) = _
  rw [← Scheme.Hom.comp_preimage, h, sn, prod.lift_snd]
  rfl

/-- The chart `Spec R[x]_(xᵢ) → Proj R[x]`. -/
abbrev a (i : ι) : Spec (.of (Away (𝒜 R) ((φ ι R) (X i)))) ⟶ Proj (𝒜 R) :=
  Proj.awayι (𝒜 R) ((φ ι R) (X i)) ((φ ι R).2 (X_deg ι ℤ i)) one_pos

/-- The chart `Spec ℤ[x]_(xᵢ) → Proj ℤ[x]`. -/
abbrev b (i : ι) : Spec (.of (Away (𝒜 ℤ) (X i))) ⟶ Proj (𝒜 ℤ) :=
  Proj.awayι (𝒜 ℤ) (X i) (X_deg ι ℤ i) one_pos

/-- The constants of the chart ring. -/
def ψ (i : ι) : CommRingCat.of R ⟶ CommRingCat.of (Away (𝒜 R) ((φ ι R) (X i))) :=
  CommRingCat.ofHom ((fromZeroRingHom (𝒜 R) _).comp (algebraMap R (𝒜 R 0)))

theorem a_fst (i : ι) : (a ι R i ≫ h ι R) ≫ prod.fst = Spec.map (ψ ι R i) := by
  rw [Category.assoc, h, prod.lift_fst, str, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

theorem a_snd (i : ι) : (a ι R i ≫ h ι R) ≫ prod.snd =
    Spec.map (CommRingCat.ofHom (Away.map (φ ι R) (X i))) ≫ b ι i := by
  rw [Category.assoc, h, prod.lift_snd, g]
  exact Proj.awayι_comp_map (φ ι R) (irrelevant_map ι R) one_pos (X i) (X_deg ι ℤ i)

/-- For an open immersion, `appLE` from its image to `⊤` is bijective. -/
theorem appLE_bijective {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsOpenImmersion f] (V : Z.Opens)
    (hV : V = f ''ᵁ ⊤) (e : ⊤ ≤ f ⁻¹ᵁ V) : Function.Bijective (f.appLE V ⊤ e).hom := by
  subst hV
  have : f.appLE (f ''ᵁ ⊤) ⊤ e = (f.appIso ⊤).hom := (Scheme.Hom.appIso_hom' f ⊤).symm
  rw [this]
  exact ConcreteCategory.bijective_of_isIso _

theorem appLE_congr {Y Z : Scheme.{0}} {f f' : Y ⟶ Z} (hf : f = f') (V : Z.Opens) (W : Y.Opens)
    (e : W ≤ f ⁻¹ᵁ V) : f.appLE V W e = f'.appLE V W (hf ▸ e) := by
  subst hf; rfl

theorem range_a (i : ι) : Proj.basicOpen (𝒜 R) ((φ ι R) (X i)) = a ι R i ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange, Proj.opensRange_awayι]

theorem range_b (i : ι) : Proj.basicOpen (𝒜 ℤ) (X i) = b ι i ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange, Proj.opensRange_awayι]

theorem top_le (i : ι) : ⊤ ≤ (a ι R i ≫ h ι R) ⁻¹ᵁ (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) := by
  rw [Scheme.Hom.comp_preimage, preimage_U, range_a, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.preimage_opensRange]

/-- The ring of the chart `D₊(xᵢ)` of `Proj R[x]` is generated by the constants and by the chart ring of
`Proj ℤ[x]`. -/
theorem generated [Fintype ι] (i : ι) (T : Subring (Away (𝒜 R) ((φ ι R) (X i))))
    (hc : ∀ r : R, ψ ι R i r ∈ T) (hm : ∀ s, Away.map (φ ι R) (X i) s ∈ T) (x) : x ∈ T := by
  let T' : Subalgebra (𝒜 R 0) (Away (𝒜 R) ((φ ι R) (X i))) :=
    { T with
      algebraMap_mem' := fun r => by
        have hr : (r : MvPolynomial ι R) = C ((r : MvPolynomial ι R).coeff 0) :=
          totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (r.2 : IsHomogeneous _ 0).totalDegree_le)
        have : r = algebraMap R (𝒜 R 0) ((r : MvPolynomial ι R).coeff 0) := Subtype.ext hr
        rw [this]
        exact hc _ }
  have htop := Away.adjoin_mk_prod_pow_eq_top ((φ ι R).2 (X_deg ι ℤ i)) ι X (adjoin_X ι R)
    (fun _ => 1) (fun j => X_deg ι R j)
  have hle : ⊤ ≤ T' := by
    rw [← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, ai, hai, -, rfl⟩
    have hZ : (∏ j, (X j : MvPolynomial ι ℤ) ^ ai j) ∈ 𝒜 ℤ (n • 1) :=
      hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ X_deg ι ℤ j
    have e := hm (Away.mk (𝒜 ℤ) (X_deg ι ℤ i) n _ hZ)
    rw [Away.map_mk] at e
    show _ ∈ T
    convert e using 2
    simp [φ]
  exact hle (Algebra.mem_top (x := x))

theorem appLE_top {Y Z : Scheme.{0}} (f : Y ⟶ Z) (e : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop :=
  Scheme.Hom.appLE_eq_app f

theorem top_le_b (i : ι) : ⊤ ≤ b ι i ⁻¹ᵁ Proj.basicOpen (𝒜 ℤ) (X i) := by
  rw [range_b, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_opensRange]

/-- The chart `Spec R[x]_(xᵢ) → Spec R × Spec ℤ[x]_(xᵢ)` of the comparison morphism is surjective on rings. -/
theorem surj_j [Fintype ι] (i : ι) :
    Function.Surjective ((a ι R i ≫ h ι R).appLE (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) ⊤
      (top_le ι R i)).hom := by
  intro w
  let Γi := (Scheme.ΓSpecIso (CommRingCat.of (Away (𝒜 R) ((φ ι R) (X i))))).inv.hom
  let T := ((a ι R i ≫ h ι R).appLE (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) ⊤
      (top_le ι R i)).hom.range
  have key : ∀ x, Γi x ∈ T := by
    intro x
    refine generated ι R i (T.comap Γi) (fun r => ?_) (fun s => ?_) x
    · -- the constants come from `Spec R`
      let c : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
      refine ⟨(prod.fst : Spec (.of R) ⨯ Proj (𝒜 ℤ) ⟶ _).appLE ⊤ _ le_top c, ?_⟩
      have e1 := congrArg (fun q => q.hom c) (Scheme.Hom.appLE_comp_appLE (a ι R i ≫ h ι R) prod.fst ⊤
        (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) ⊤ le_top (top_le ι R i))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
      refine e1.trans ?_
      rw [appLE_congr (a_fst ι R i), appLE_top]
      exact (congrArg (fun q => q.hom r) (Scheme.ΓSpecIso_inv_naturality (ψ ι R i))).symm
    · -- the chart ring of `Proj ℤ[x]`
      let m := CommRingCat.ofHom (Away.map (φ ι R) (X i))
      let z : Γ(Spec (.of (Away (𝒜 ℤ) (X i))), ⊤) := (Scheme.ΓSpecIso _).inv s
      obtain ⟨y, hy⟩ := (appLE_bijective (b ι i) _ (range_b ι i) (top_le_b ι i)).2 z
      refine ⟨(sn ι R).appLE (Proj.basicOpen (𝒜 ℤ) (X i)) (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) le_rfl y, ?_⟩
      have e1 := congrArg (fun q => q.hom y) (Scheme.Hom.appLE_comp_appLE (a ι R i ≫ h ι R) (sn ι R)
        (Proj.basicOpen (𝒜 ℤ) (X i)) (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens) ⊤ le_rfl (top_le ι R i))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
      have e3 := congrArg (fun q => q.hom y) (Scheme.Hom.appLE_comp_appLE (Spec.map m) (b ι i)
        (Proj.basicOpen (𝒜 ℤ) (X i)) ⊤ ⊤ (top_le_b ι i) le_top)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e3
      refine e1.trans ?_
      rw [appLE_congr (a_snd ι R i), ← e3, hy, appLE_top]
      exact (congrArg (fun q => q.hom s) (Scheme.ΓSpecIso_inv_naturality m)).symm
  obtain ⟨v, hv⟩ := key ((Scheme.ΓSpecIso _).hom.hom w)
  refine ⟨v, hv.trans ?_⟩
  exact congrArg (fun q => q.hom w) (Scheme.ΓSpecIso _).hom_inv_id

theorem surj_app [Fintype ι] (i : ι) :
    Function.Surjective ((h ι R).app (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens)).hom := by
  intro y
  have hb := appLE_bijective (a ι R i) (h ι R ⁻¹ᵁ (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens))
    ((preimage_U ι R i).trans (range_a ι R i)) (top_le ι R i)
  obtain ⟨z, hz⟩ := surj_j ι R i (((a ι R i).appLE (h ι R ⁻¹ᵁ (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens))
    ⊤ (top_le ι R i)).hom y)
  refine ⟨z, hb.1 ?_⟩
  rw [← hz, Scheme.Hom.comp_appLE]
  rfl

theorem surj_of_eq {Y Z : Scheme.{0}} (f : Y ⟶ Z) (W W' : Z.Opens) (hW : W' = W)
    (hs : Function.Surjective (f.app W).hom) : Function.Surjective (f.app W').hom := by
  subst hW; exact hs

set_option backward.isDefEq.respectTransparency false in
/-- **`Proj R[x] → Spec R × Proj ℤ[x]` is a closed immersion** (it is in fact an isomorphism). -/
theorem isClosedImmersion_h [Fintype ι] : IsClosedImmersion (h ι R) := by
  refine HasAffineProperty.of_iSup_eq_top (P := @IsClosedImmersion) (U ι R) (iSup_U ι R) (fun i => ?_)
  refine ⟨?_, ?_⟩
  · show IsAffine (h ι R ⁻¹ᵁ (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens)).toScheme
    rw [preimage_U]
    exact Proj.isAffineOpen_basicOpen _ _ ((φ ι R).2 (X_deg ι ℤ i)) one_pos
  · show Function.Surjective (h ι R ∣_ (U ι R i : (Spec (.of R) ⨯ Proj (𝒜 ℤ)).Opens)).appTop.hom
    simp only [morphismRestrict_appTop, CommRingCat.hom_comp,
      RingHom.surjective_respectsIso.cancel_right_isIso]
    exact surj_of_eq (h ι R) _ _ (Scheme.Opens.ι_image_top _) (surj_app ι R i)

end

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A closed subscheme of `Proj k[x]`, over `k`, is projective in OpenAI's sense. -/
theorem projective_comp (k : Type) [Field k] (n : ℕ) (X : Scheme.{0})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion i] :
    OAI.ArithmeticGeometry.FunctionField.Projective (i ≫ str (Fin (n + 1)) k) := by
  refine ⟨Fin (n + 1), inferInstance, i ≫ g (Fin (n + 1)) k, ?_⟩
  rw [← prod.comp_lift]
  have := isClosedImmersion_h (Fin (n + 1)) k
  exact inferInstanceAs (IsClosedImmersion (i ≫ h (Fin (n + 1)) k))

/-- **Piece (d)(a): reader B's projectivity gives OpenAI's.** A closed immersion `i : X ⟶ ℙⁿ_k` over `k` gives
`g := i ≫ (ℙⁿ_k → Proj ℤ[x])` with `prod.lift f g = i ≫ h` a closed immersion. -/
theorem projective_of (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    (hf : ReaderTateB.IsProjectiveOver f) : OAI.ArithmeticGeometry.FunctionField.Projective f := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  exact @projective_comp k _ n X i hi

end TateBProj
