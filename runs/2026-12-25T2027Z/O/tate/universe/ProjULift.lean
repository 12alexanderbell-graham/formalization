import Closure.FFUnivSchemeULift

/-!
# `Proj` along the universe lift (general tool)

Run 2026-12-25T2027Z (auditor, under run 2026-12-25T1827Z's `LOCK`), for piece (u5) of
`runs/2026-12-25T1227Z/O/tate/UNIVERSE_ROUTE.md` ("`IsProjectiveOver` along the lift"). Mathlib only.

For graded rings `𝒜` on `A : Type v` and `ℬ` on `B : Type (max v w)` and mutually inverse graded ring maps
`e : 𝒜 →+*ᵍ ℬ`, `e' : ℬ →+*ᵍ 𝒜` (Mathlib's `𝒜 →+*ᵍ ℬ` and its point and section maps `ProjectiveSpectrum.comap`,
`Proj.comapStructureSheaf` are universe polymorphic; only `Proj.map` is not):
* `homeo`: `ProjectiveSpectrum ℬ ≃ₜ ULift (ProjectiveSpectrum 𝒜)`, `p ↦ up (e⁻¹ p)`;
* `secEquiv`: on every open, sections of `Proj ℬ` over the preimage are `ULift` of sections of `Proj 𝒜`
  (`comapStructureSheaf e'` and `comapStructureSheaf e` are inverse: `map_comp_eq`);
* **`projLiftIso : Proj ℬ ≅ schemeLift.{w, v}.obj (Proj 𝒜)`**.
-/

universe w v

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite HomogeneousLocalization HomogeneousIdeal Graded

namespace UnivProjLift

noncomputable section

variable {A : Type v} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
  {B : Type (max v w)} {τ : Type*} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]

/-- The irrelevant ideal condition of `ProjectiveSpectrum.comap` for a graded map with a right inverse. -/
theorem irr_le {A' B' σ' τ' : Type*} [CommRing A'] [SetLike σ' A'] [AddSubgroupClass σ' A'] {𝒜' : ℕ → σ'}
    [GradedRing 𝒜'] [CommRing B'] [SetLike τ' B'] [AddSubgroupClass τ' B'] {ℬ' : ℕ → τ'} [GradedRing ℬ']
    (f : 𝒜' →+*ᵍ ℬ') (f' : ℬ' →+*ᵍ 𝒜') (h : ∀ b, f (f' b) = b) : ℬ'₊ ≤ 𝒜'₊.map f := by
  rw [irrelevant_le]
  intro i hi b hb
  change b ∈ (𝒜'₊.map f).toIdeal
  rw [← h b]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem 𝒜' hi (map_mem f' hb))

variable (e : 𝒜 →+*ᵍ ℬ) (e' : ℬ →+*ᵍ 𝒜) (h1 : ∀ a, e' (e a) = a) (h2 : ∀ b, e (e' b) = b)

include h1 h2 in
theorem comap_comap (q : ProjectiveSpectrum 𝒜) :
    ProjectiveSpectrum.comap e (irr_le e e' h2) (ProjectiveSpectrum.comap e' (irr_le e' e h1) q) = q := by
  ext a
  change e' (e a) ∈ q.asHomogeneousIdeal ↔ a ∈ q.asHomogeneousIdeal
  rw [h1]

include h1 h2 in
theorem comap_comap' (p : ProjectiveSpectrum ℬ) :
    ProjectiveSpectrum.comap e' (irr_le e' e h1) (ProjectiveSpectrum.comap e (irr_le e e' h2) p) = p := by
  ext b
  change e (e' b) ∈ p.asHomogeneousIdeal ↔ b ∈ p.asHomogeneousIdeal
  rw [h2]

/-- **`ProjectiveSpectrum ℬ ≃ₜ ULift (ProjectiveSpectrum 𝒜)`.** -/
def homeo : ProjectiveSpectrum ℬ ≃ₜ ULift.{w} (ProjectiveSpectrum 𝒜) where
  toFun p := ULift.up (ProjectiveSpectrum.comap e (irr_le e e' h2) p)
  invFun q := ProjectiveSpectrum.comap e' (irr_le e' e h1) q.down
  left_inv p := comap_comap' e e' h1 h2 p
  right_inv q := congrArg ULift.up (comap_comap e e' h1 h2 q.down)
  continuous_toFun := continuous_uliftUp.comp (ProjectiveSpectrum.comap e _).continuous
  continuous_invFun := (ProjectiveSpectrum.comap e' _).continuous.comp continuous_uliftDown

/-- A graded endomorphism that is the identity, between the stalks of a section at two equal points (any grading,
any universe). -/
theorem map_eq_of_id {C ρ : Type*} [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C] {𝒞 : ℕ → ρ} [GradedRing 𝒞]
    {U : Opens (ProjectiveSpectrum 𝒞)} (t : ∀ x : U, AtPrime 𝒞 x.1.asHomogeneousIdeal.toIdeal) (g : 𝒞 →+*ᵍ 𝒞)
    (hg : ∀ a, g a = a) (x y : U) (hxy : x = y)
    (hle : x.1.asHomogeneousIdeal.toIdeal.primeCompl ≤ y.1.asHomogeneousIdeal.toIdeal.primeCompl.comap g) :
    HomogeneousLocalization.map g hle (t x) = t y := by
  subst hxy
  obtain rfl : g = GradedRingHom.id 𝒞 := GradedRingHom.ext hg
  rw [HomogeneousLocalization.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The value of Mathlib's section map at a point (any gradings, any universes). -/
theorem comapStructureSheaf_apply {C ρ D υ : Type*} [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
    {𝒞 : ℕ → ρ} [GradedRing 𝒞] [CommRing D] [SetLike υ D] [AddSubgroupClass υ D] {𝒟 : ℕ → υ} [GradedRing 𝒟]
    (f : 𝒞 →+*ᵍ 𝒟) (hf : 𝒟₊ ≤ 𝒞₊.map f)
    (U : Opens (ProjectiveSpectrum 𝒞)) (V : Opens (ProjectiveSpectrum 𝒟))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1)
    (s : (ProjectiveSpectrum.Proj.structureSheaf 𝒞).1.obj (op U)) (y : V) :
    (Proj.comapStructureSheaf f hf U V hUV s).1 y =
      HomogeneousLocalization.localRingHom f _ y.1.asHomogeneousIdeal.toIdeal rfl
        (s.1 ⟨ProjectiveSpectrum.comap f hf y.1, hUV y.2⟩) := rfl

/-- Two `localRingHom`s along graded maps whose composite is the identity, between the stalks of a section at two
equal points (any gradings, any universes). -/
theorem localRingHom_comp_eq {C ρ D υ : Type*} [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
    {𝒞 : ℕ → ρ} [GradedRing 𝒞] [CommRing D] [SetLike υ D] [AddSubgroupClass υ D] {𝒟 : ℕ → υ} [GradedRing 𝒟]
    (f : 𝒞 →+*ᵍ 𝒟) (g : 𝒟 →+*ᵍ 𝒞) (hgf : ∀ c, g (f c) = c) {U : Opens (ProjectiveSpectrum 𝒞)}
    (t : ∀ x : U, AtPrime 𝒞 x.1.asHomogeneousIdeal.toIdeal) (x y : U) (hxy : x = y) (J : Ideal D) [J.IsPrime]
    (h1 : x.1.asHomogeneousIdeal.toIdeal = J.comap f) (h2 : J = y.1.asHomogeneousIdeal.toIdeal.comap g) :
    HomogeneousLocalization.localRingHom g J _ h2 (HomogeneousLocalization.localRingHom f _ J h1 (t x)) = t y := by
  unfold HomogeneousLocalization.localRingHom
  exact (HomogeneousLocalization.map_map _ _ _).trans (map_eq_of_id t _ (fun c => hgf c) _ _ hxy _)

set_option backward.isDefEq.respectTransparency false in
/-- The composite of two section maps at a point, by unfolding. -/
theorem comapStructureSheaf_comp_apply {C ρ D υ : Type*} [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
    {𝒞 : ℕ → ρ} [GradedRing 𝒞] [CommRing D] [SetLike υ D] [AddSubgroupClass υ D] {𝒟 : ℕ → υ} [GradedRing 𝒟]
    (f : 𝒞 →+*ᵍ 𝒟) (g : 𝒟 →+*ᵍ 𝒞) (hf : 𝒟₊ ≤ 𝒞₊.map f) (hg : 𝒞₊ ≤ 𝒟₊.map g)
    (U : Opens (ProjectiveSpectrum 𝒞)) (V : Opens (ProjectiveSpectrum 𝒟))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1) (hVU : U.1 ⊆ ProjectiveSpectrum.comap g hg ⁻¹' V.1)
    (s : (ProjectiveSpectrum.Proj.structureSheaf 𝒞).1.obj (op U)) (x : U) :
    (Proj.comapStructureSheaf g hg V U hVU (Proj.comapStructureSheaf f hf U V hUV s)).1 x =
      HomogeneousLocalization.localRingHom g _ x.1.asHomogeneousIdeal.toIdeal rfl
        (HomogeneousLocalization.localRingHom f _ (ProjectiveSpectrum.comap g hg x.1).asHomogeneousIdeal.toIdeal rfl
          (s.1 ⟨ProjectiveSpectrum.comap f hf (ProjectiveSpectrum.comap g hg x.1), hUV (hVU x.2)⟩)) := rfl

/-- **Two section maps along mutually inverse graded maps compose to the identity** (any gradings, any universes;
stated over variables, then applied with `exact`). -/
theorem comapStructureSheaf_comp_eq {C ρ D υ : Type*} [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
    {𝒞 : ℕ → ρ} [GradedRing 𝒞] [CommRing D] [SetLike υ D] [AddSubgroupClass υ D] {𝒟 : ℕ → υ} [GradedRing 𝒟]
    (f : 𝒞 →+*ᵍ 𝒟) (g : 𝒟 →+*ᵍ 𝒞) (hgf : ∀ c, g (f c) = c) (hf : 𝒟₊ ≤ 𝒞₊.map f) (hg : 𝒞₊ ≤ 𝒟₊.map g)
    (U : Opens (ProjectiveSpectrum 𝒞)) (V : Opens (ProjectiveSpectrum 𝒟))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1) (hVU : U.1 ⊆ ProjectiveSpectrum.comap g hg ⁻¹' V.1)
    (s : (ProjectiveSpectrum.Proj.structureSheaf 𝒞).1.obj (op U)) :
    Proj.comapStructureSheaf g hg V U hVU (Proj.comapStructureSheaf f hf U V hUV s) = s := by
  apply Subtype.ext
  funext x
  have hx : ProjectiveSpectrum.comap f hf (ProjectiveSpectrum.comap g hg x.1) = x.1 := by
    ext a
    change g (f a) ∈ x.1.asHomogeneousIdeal ↔ a ∈ x.1.asHomogeneousIdeal
    rw [hgf]
  refine (comapStructureSheaf_comp_apply f g hf hg U V hUV hVU s x).trans ?_
  exact localRingHom_comp_eq f g hgf s.1
    ⟨ProjectiveSpectrum.comap f hf (ProjectiveSpectrum.comap g hg x.1), hUV (hVU x.2)⟩ x (Subtype.ext hx)
    (ProjectiveSpectrum.comap g hg x.1).asHomogeneousIdeal.toIdeal rfl rfl

/-- **Sections over matching opens**: `Γ(WB, Proj ℬ) ≃+* Γ(WA, Proj 𝒜)` when `WB` is the preimage of `WA` under
`comap e`. -/
def secEquiv (WA : Opens (ProjectiveSpectrum 𝒜)) (WB : Opens (ProjectiveSpectrum ℬ))
    (hB : ∀ p, p ∈ WB ↔ ProjectiveSpectrum.comap e (irr_le e e' h2) p ∈ WA) :
    (ProjectiveSpectrum.Proj.structureSheaf ℬ).1.obj (op WB) ≃+* (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj (op WA) where
  toFun := Proj.comapStructureSheaf e' (irr_le e' e h1) WB WA (fun q hq => (hB _).mpr (by
    rw [comap_comap e e' h1 h2]; exact hq))
  invFun := Proj.comapStructureSheaf e (irr_le e e' h2) WA WB (fun p hp => (hB p).mp hp)
  left_inv s := comapStructureSheaf_comp_eq e' e h2 _ _ _ _ _ _ s
  right_inv t := comapStructureSheaf_comp_eq e e' h1 _ _ _ _ _ _ t
  map_mul' := map_mul _
  map_add' := map_add _

/-- The carrier isomorphism `Proj ℬ ≅ lift (Proj 𝒜)`. -/
def topIso : (Proj ℬ).carrier ≅ (FFUniv.liftLRS.{w, v} (Proj 𝒜).toLocallyRingedSpace).carrier :=
  TopCat.isoOfHomeo (homeo e e' h1 h2)

/-- The component of the sheaf isomorphism at a lifted open. -/
def secIsoApp (U : (Opens (FFUniv.liftLRS.{w, v} (Proj 𝒜).toLocallyRingedSpace).carrier)ᵒᵖ) :
    ((topIso e e' h1 h2).hom _* (Proj ℬ).presheaf).obj U ≅
      (FFUniv.liftLRS.{w, v} (Proj 𝒜).toLocallyRingedSpace).presheaf.obj U :=
  ((secEquiv e e' h1 h2 ((FFUniv.opensEquiv.{w, v} (Proj 𝒜).carrier).functor.obj U.unop)
    ((Opens.map (topIso e e' h1 h2).hom).obj U.unop) (fun _ => Iff.rfl)).trans
      (ULift.ringEquiv.{v, w}).symm).toCommRingCatIso

set_option backward.isDefEq.respectTransparency false in
/-- **The sheaf isomorphism.** -/
def secIso : (topIso e e' h1 h2).hom _* (Proj ℬ).presheaf ≅
    (FFUniv.liftLRS.{w, v} (Proj 𝒜).toLocallyRingedSpace).presheaf :=
  NatIso.ofComponents (secIsoApp e e' h1 h2) (fun _ => by ext; rfl)

/-- **`Proj ℬ ≅ lift (Proj 𝒜)` as locally ringed spaces.** -/
def lrsIso : (Proj ℬ).toLocallyRingedSpace ≅ FFUniv.liftLRS.{w, v} (Proj 𝒜).toLocallyRingedSpace :=
  LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.forgetToPresheafedSpace.preimageIso
    (PresheafedSpace.isoOfComponents (topIso e e' h1 h2) (secIso e e' h1 h2)))

/-- **`Proj` along the universe lift: `Proj ℬ ≅ schemeLift (Proj 𝒜)`** for mutually inverse graded ring maps
between a graded ring in universe `v` and one in universe `max v w`. -/
def projLiftIso : Proj ℬ ≅ FFUniv.schemeLift.{w, v}.obj (Proj 𝒜) :=
  Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso (lrsIso e e' h1 h2)

end

end UnivProjLift
