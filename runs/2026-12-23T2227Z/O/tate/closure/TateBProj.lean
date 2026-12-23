import Readings.TateB
import OAI.ArithmeticGeometry.FunctionField.LineBundles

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

theorem hφ : HomogeneousIdeal.irrelevant (𝒜 R) ≤ (HomogeneousIdeal.irrelevant (𝒜 ℤ)).map (φ ι R) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  intro p hp
  refine (Ideal.span_le.mpr ?_) (irrelevant_le_span ι R p hp)
  rintro _ ⟨i, rfl⟩
  have e : (φ ι R) (X i) = X i := map_X _ _
  rw [← e]
  exact Ideal.mem_map_of_mem _ (X_mem_irrelevant ι ℤ i)

/-- The map `Proj R[x] → Proj ℤ[x]` induced by `ℤ → R`. -/
def g : Proj (𝒜 R) ⟶ Proj (𝒜 ℤ) := Proj.map (φ ι R) (hφ ι R)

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
  exact Proj.awayι_comp_map (φ ι R) (hφ ι R) one_pos (X i) (X_deg ι ℤ i)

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

end

end TateBProj
