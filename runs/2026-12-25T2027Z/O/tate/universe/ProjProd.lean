import Mathlib

/-!
# `Proj R[x] ⟶ Spec R ⨯ Proj Z[x]` is a closed immersion, for any ring map `Z → R`, in any universe (general tool)

Run 2026-12-25T2027Z (auditor), for piece (u5) of `runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md`. Mathlib only.
Run 2026-12-23T2227Z's `TateBProj.isClosedImmersion_h` (`runs/2026-12-23T2227Z/O/tate/closure/TateBProj.lean`) at
universe 0 and `Z = ℤ`, re-stated for `R Z : Type u` and any `Algebra Z R`, with the same chart-by-chart proof
(the only changes: `ℤ ↦ Z`, `Int.castRingHom R ↦ algebraMap Z R`, `Scheme.{0} ↦ Scheme.{u}`). With `Z = ULift ℤ`
(`Spec (ULift ℤ)` is terminal in every universe) it gives OpenAI's `Projective` shape at every universe, so that a
lowered surface needs no comparison of reader B's `PPstr` across universes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MvPolynomial HomogeneousLocalization

set_option backward.isDefEq.respectTransparency.types false

namespace UnivProjProd

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ι : Type) (R : Type u) [CommRing R] (Z : Type u) [CommRing Z] [Algebra Z R]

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

/-- Change of coefficients `Z[x] → R[x]` as a graded ring hom. -/
def φ : 𝒜 Z →+*ᵍ 𝒜 R where
  toRingHom := MvPolynomial.map (algebraMap Z R)
  map_mem hx := (mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp hx).map (algebraMap Z R))

theorem X_mem_irrelevant (S : Type*) [CommRing S] (i : ι) :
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

theorem irrelevant_map : HomogeneousIdeal.irrelevant (𝒜 R) ≤ (HomogeneousIdeal.irrelevant (𝒜 Z)).map (φ ι R Z) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  intro p hp
  refine (Ideal.span_le.mpr ?_) (irrelevant_le_span ι R p hp)
  rintro _ ⟨i, rfl⟩
  have e : (φ ι R Z) (X i) = X i := map_X _ _
  rw [← e]
  exact Ideal.mem_map_of_mem _ (X_mem_irrelevant ι Z i)

/-- The map `Proj R[x] → Proj Z[x]` induced by `Z → R`. -/
def g : Proj (𝒜 R) ⟶ Proj (𝒜 Z) := Proj.map (φ ι R Z) (irrelevant_map ι R Z)

theorem X_deg (S : Type*) [CommRing S] (i : ι) : (X i : MvPolynomial ι S) ∈ 𝒜 S 1 := isHomogeneous_X S i

/-! ## The closed immersion `Proj R[x] → Spec R × Proj Z[x]` -/

/-- The structure morphism `Proj R[x] → Spec R` (reader B's `PPstr` for `R = k`, `ι = Fin (n+1)`). -/
def str : Proj (𝒜 R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (𝒜 R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 R 0)))

/-- The comparison morphism. -/
def h : Proj (𝒜 R) ⟶ Spec (.of R) ⨯ Proj (𝒜 Z) := prod.lift (str ι R) (g ι R Z)

instance isAffineHom_snd : IsAffineHom (prod.snd : Spec (.of R) ⨯ Proj (𝒜 Z) ⟶ _) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasBinaryProduct' _ _) inferInstance

/-- The second projection. -/
abbrev sn : Spec (.of R) ⨯ Proj (𝒜 Z) ⟶ Proj (𝒜 Z) := prod.snd

/-- The affine opens `Spec R × D₊(xᵢ)` of the target. -/
def U (i : ι) : (Spec (.of R) ⨯ Proj (𝒜 Z)).affineOpens :=
  ⟨sn ι R Z ⁻¹ᵁ Proj.basicOpen (𝒜 Z) (X i),
    (Proj.isAffineOpen_basicOpen (𝒜 Z) (X i) (X_deg ι Z i) one_pos).preimage _⟩

theorem iSup_U : ⨆ i, ((U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).affineOpens) :
    (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) = ⊤ := by
  change ⨆ i, sn ι R Z ⁻¹ᵁ Proj.basicOpen (𝒜 Z) (X i) = ⊤
  rw [← Scheme.Hom.preimage_iSup, iSup_basicOpen, Scheme.Hom.preimage_top]

theorem preimage_U (i : ι) :
    h ι R Z ⁻¹ᵁ (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) =
      Proj.basicOpen (𝒜 R) ((φ ι R Z) (X i)) := by
  show h ι R Z ⁻¹ᵁ (sn ι R Z ⁻¹ᵁ Proj.basicOpen (𝒜 Z) (X i)) = _
  rw [← Scheme.Hom.comp_preimage, h, sn, prod.lift_snd]
  rfl

/-- The chart `Spec R[x]_(xᵢ) → Proj R[x]`. -/
abbrev a (i : ι) : Spec (.of (Away (𝒜 R) ((φ ι R Z) (X i)))) ⟶ Proj (𝒜 R) :=
  Proj.awayι (𝒜 R) ((φ ι R Z) (X i)) ((φ ι R Z).2 (X_deg ι Z i)) one_pos

/-- The chart `Spec Z[x]_(xᵢ) → Proj Z[x]`. -/
abbrev b (i : ι) : Spec (.of (Away (𝒜 Z) (X i))) ⟶ Proj (𝒜 Z) :=
  Proj.awayι (𝒜 Z) (X i) (X_deg ι Z i) one_pos

/-- The constants of the chart ring. -/
def ψ (i : ι) : CommRingCat.of R ⟶ CommRingCat.of (Away (𝒜 R) ((φ ι R Z) (X i))) :=
  CommRingCat.ofHom ((fromZeroRingHom (𝒜 R) _).comp (algebraMap R (𝒜 R 0)))

theorem a_fst (i : ι) : (a ι R Z i ≫ h ι R Z) ≫ prod.fst = Spec.map (ψ ι R Z i) := by
  rw [Category.assoc, h, prod.lift_fst, str, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

theorem a_snd (i : ι) : (a ι R Z i ≫ h ι R Z) ≫ prod.snd =
    Spec.map (CommRingCat.ofHom (Away.map (φ ι R Z) (X i))) ≫ b ι Z i := by
  rw [Category.assoc, h, prod.lift_snd, g]
  exact Proj.awayι_comp_map (φ ι R Z) (irrelevant_map ι R Z) one_pos (X i) (X_deg ι Z i)

/-- For an open immersion, `appLE` from its image to `⊤` is bijective. -/
theorem appLE_bijective {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f] (V : Z.Opens)
    (hV : V = f ''ᵁ ⊤) (e : ⊤ ≤ f ⁻¹ᵁ V) : Function.Bijective (f.appLE V ⊤ e).hom := by
  subst hV
  have : f.appLE (f ''ᵁ ⊤) ⊤ e = (f.appIso ⊤).hom := (Scheme.Hom.appIso_hom' f ⊤).symm
  rw [this]
  exact ConcreteCategory.bijective_of_isIso _

theorem appLE_congr {Y Z : Scheme.{u}} {f f' : Y ⟶ Z} (hf : f = f') (V : Z.Opens) (W : Y.Opens)
    (e : W ≤ f ⁻¹ᵁ V) : f.appLE V W e = f'.appLE V W (hf ▸ e) := by
  subst hf; rfl

theorem range_a (i : ι) : Proj.basicOpen (𝒜 R) ((φ ι R Z) (X i)) = a ι R Z i ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange, Proj.opensRange_awayι]

theorem range_b (i : ι) : Proj.basicOpen (𝒜 Z) (X i) = b ι Z i ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange, Proj.opensRange_awayι]

theorem top_le (i : ι) : ⊤ ≤ (a ι R Z i ≫ h ι R Z) ⁻¹ᵁ (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) := by
  rw [Scheme.Hom.comp_preimage, preimage_U, range_a, Scheme.Hom.image_top_eq_opensRange,
    Scheme.Hom.preimage_opensRange]

/-- The ring of the chart `D₊(xᵢ)` of `Proj R[x]` is generated by the constants and by the chart ring of
`Proj Z[x]`. -/
theorem generated [Fintype ι] (i : ι) (T : Subring (Away (𝒜 R) ((φ ι R Z) (X i))))
    (hc : ∀ r : R, ψ ι R Z i r ∈ T) (hm : ∀ s, Away.map (φ ι R Z) (X i) s ∈ T) (x) : x ∈ T := by
  let T' : Subalgebra (𝒜 R 0) (Away (𝒜 R) ((φ ι R Z) (X i))) :=
    { T with
      algebraMap_mem' := fun r => by
        have hr : (r : MvPolynomial ι R) = C ((r : MvPolynomial ι R).coeff 0) :=
          totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (r.2 : IsHomogeneous _ 0).totalDegree_le)
        have : r = algebraMap R (𝒜 R 0) ((r : MvPolynomial ι R).coeff 0) := Subtype.ext hr
        rw [this]
        exact hc _ }
  have htop := Away.adjoin_mk_prod_pow_eq_top ((φ ι R Z).2 (X_deg ι Z i)) ι X (adjoin_X ι R)
    (fun _ => 1) (fun j => X_deg ι R j)
  have hle : ⊤ ≤ T' := by
    rw [← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, ai, hai, -, rfl⟩
    have hZ : (∏ j, (X j : MvPolynomial ι Z) ^ ai j) ∈ 𝒜 Z (n • 1) :=
      hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ X_deg ι Z j
    have e := hm (Away.mk (𝒜 Z) (X_deg ι Z i) n _ hZ)
    rw [Away.map_mk] at e
    show _ ∈ T
    convert e using 2
    simp [φ]
  exact hle (Algebra.mem_top (x := x))

theorem appLE_top {Y Z : Scheme.{u}} (f : Y ⟶ Z) (e : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop :=
  Scheme.Hom.appLE_eq_app f

theorem top_le_b (i : ι) : ⊤ ≤ b ι Z i ⁻¹ᵁ Proj.basicOpen (𝒜 Z) (X i) := by
  rw [range_b, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_opensRange]

/-- The chart `Spec R[x]_(xᵢ) → Spec R × Spec Z[x]_(xᵢ)` of the comparison morphism is surjective on rings. -/
theorem surj_j [Fintype ι] (i : ι) :
    Function.Surjective ((a ι R Z i ≫ h ι R Z).appLE (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) ⊤
      (top_le ι R Z i)).hom := by
  intro w
  let Γi := (Scheme.ΓSpecIso (CommRingCat.of (Away (𝒜 R) ((φ ι R Z) (X i))))).inv.hom
  let T := ((a ι R Z i ≫ h ι R Z).appLE (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) ⊤
      (top_le ι R Z i)).hom.range
  have key : ∀ x, Γi x ∈ T := by
    intro x
    refine generated ι R Z i (T.comap Γi) (fun r => ?_) (fun s => ?_) x
    · -- the constants come from `Spec R`
      let c : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
      refine ⟨(prod.fst : Spec (.of R) ⨯ Proj (𝒜 Z) ⟶ _).appLE ⊤ _ le_top c, ?_⟩
      have e1 := congrArg (fun q => q.hom c) (Scheme.Hom.appLE_comp_appLE (a ι R Z i ≫ h ι R Z) prod.fst ⊤
        (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) ⊤ le_top (top_le ι R Z i))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
      refine e1.trans ?_
      rw [appLE_congr (a_fst ι R Z i), appLE_top]
      exact (congrArg (fun q => q.hom r) (Scheme.ΓSpecIso_inv_naturality (ψ ι R Z i))).symm
    · -- the chart ring of `Proj Z[x]`
      let m := CommRingCat.ofHom (Away.map (φ ι R Z) (X i))
      let z : Γ(Spec (.of (Away (𝒜 Z) (X i))), ⊤) := (Scheme.ΓSpecIso _).inv s
      obtain ⟨y, hy⟩ := (appLE_bijective (b ι Z i) _ (range_b ι Z i) (top_le_b ι Z i)).2 z
      refine ⟨(sn ι R Z).appLE (Proj.basicOpen (𝒜 Z) (X i)) (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) le_rfl y, ?_⟩
      have e1 := congrArg (fun q => q.hom y) (Scheme.Hom.appLE_comp_appLE (a ι R Z i ≫ h ι R Z) (sn ι R Z)
        (Proj.basicOpen (𝒜 Z) (X i)) (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens) ⊤ le_rfl (top_le ι R Z i))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
      have e3 := congrArg (fun q => q.hom y) (Scheme.Hom.appLE_comp_appLE (Spec.map m) (b ι Z i)
        (Proj.basicOpen (𝒜 Z) (X i)) ⊤ ⊤ (top_le_b ι Z i) le_top)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e3
      refine e1.trans ?_
      rw [appLE_congr (a_snd ι R Z i), ← e3, hy, appLE_top]
      exact (congrArg (fun q => q.hom s) (Scheme.ΓSpecIso_inv_naturality m)).symm
  obtain ⟨v, hv⟩ := key ((Scheme.ΓSpecIso _).hom.hom w)
  refine ⟨v, hv.trans ?_⟩
  exact congrArg (fun q => q.hom w) (Scheme.ΓSpecIso _).hom_inv_id

theorem surj_app [Fintype ι] (i : ι) :
    Function.Surjective ((h ι R Z).app (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens)).hom := by
  intro y
  have hb := appLE_bijective (a ι R Z i) (h ι R Z ⁻¹ᵁ (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens))
    ((preimage_U ι R Z i).trans (range_a ι R Z i)) (top_le ι R Z i)
  obtain ⟨z, hz⟩ := surj_j ι R Z i (((a ι R Z i).appLE (h ι R Z ⁻¹ᵁ (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens))
    ⊤ (top_le ι R Z i)).hom y)
  refine ⟨z, hb.1 ?_⟩
  rw [← hz, Scheme.Hom.comp_appLE]
  rfl

theorem surj_of_eq {Y Z : Scheme.{u}} (f : Y ⟶ Z) (W W' : Z.Opens) (hW : W' = W)
    (hs : Function.Surjective (f.app W).hom) : Function.Surjective (f.app W').hom := by
  subst hW; exact hs

set_option backward.isDefEq.respectTransparency false in
/-- **`Proj R[x] → Spec R × Proj Z[x]` is a closed immersion** (it is in fact an isomorphism). -/
theorem isClosedImmersion_h [Fintype ι] : IsClosedImmersion (h ι R Z) := by
  refine HasAffineProperty.of_iSup_eq_top (P := @IsClosedImmersion) (U ι R Z) (iSup_U ι R Z) (fun i => ?_)
  refine ⟨?_, ?_⟩
  · show IsAffine (h ι R Z ⁻¹ᵁ (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens)).toScheme
    rw [preimage_U]
    exact Proj.isAffineOpen_basicOpen _ _ ((φ ι R Z).2 (X_deg ι Z i)) one_pos
  · show Function.Surjective (h ι R Z ∣_ (U ι R Z i : (Spec (.of R) ⨯ Proj (𝒜 Z)).Opens)).appTop.hom
    simp only [morphismRestrict_appTop, CommRingCat.hom_comp,
      RingHom.surjective_respectsIso.cancel_right_isIso]
    exact surj_of_eq (h ι R Z) _ _ (Scheme.Opens.ι_image_top _) (surj_app ι R Z i)

end

end UnivProjProd
