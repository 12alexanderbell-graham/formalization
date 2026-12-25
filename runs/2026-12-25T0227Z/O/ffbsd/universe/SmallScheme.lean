import Closure.FFUnivLowerScheme

/-!
# When a scheme is small (general tool)

Run 2026-12-25T0227Z, the smallness hypothesis of `lowerScheme` (`LowerScheme.lean`), for
`runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only. A scheme with a `v`-small cover by affine opens
whose rings of sections are `v`-small has `v`-small points (`small_of_affineCover`) and `v`-small rings of
sections over every open (`small_sections_of_affineCover`), so it is the universe lift of a scheme in `Scheme.{v}`
(`mem_essImage_of_affineCover`).
-/

universe w v u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite Topology

namespace FFUniv

/-- A localization of a small ring away from an element is small. -/
theorem small_of_isLocalization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] [Small.{v} R] : Small.{v} S := by
  refine small_of_surjective (f := fun p : R × M => IsLocalization.mk' S p.1 p.2) (fun z => ?_)
  obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.mk'_surjective M z
  exact ⟨(x, y), h⟩

/-- The prime spectrum of a small ring is small. -/
instance small_primeSpectrum (R : Type*) [CommRing R] [Small.{v} R] : Small.{v} (PrimeSpectrum R) :=
  small_of_injective (f := fun p : PrimeSpectrum R => (p.asIdeal : Set R))
    (fun _ _ h => PrimeSpectrum.ext (SetLike.coe_injective h))

variable {X : Scheme.{u}}

/-- Sections over an open covered by a small family of opens with small sections are small. -/
theorem small_sections_of_cover (U : X.Opens) {κ : Type*} [Small.{v} κ] (W : κ → X.Opens) (hW : U ≤ ⨆ k, W k)
    (hWU : ∀ k, W k ≤ U) [∀ k, Small.{v} Γ(X, W k)] : Small.{v} Γ(X, U) :=
  small_of_injective (f := fun s : Γ(X, U) => fun k => X.presheaf.map (homOfLE (hWU k)).op s)
    (fun s t h => X.sheaf.eq_of_locally_eq' W U (fun k => homOfLE (hWU k)) hW s t (fun k => congrFun h k))

variable {ι : Type*} [Small.{v} ι] (V : ι → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
  [hR : ∀ i, Small.{v} Γ(X, V i)]

include hV hcov in
/-- **Sections over every open are small.** -/
theorem small_sections_of_affineCover (U : X.Opens) : Small.{v} Γ(X, U) := by
  let κ := Σ i, {f : Γ(X, V i) // X.basicOpen f ≤ U}
  have : ∀ k : κ, Small.{v} Γ(X, X.basicOpen k.2.1) := fun k =>
    have := (hV k.1).isLocalization_basicOpen k.2.1
    small_of_isLocalization (Submonoid.powers k.2.1)
  refine small_sections_of_cover (κ := κ) U (fun k => X.basicOpen k.2.1) ?_ (fun k => k.2.2)
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x ∈ V i := by
    have : x ∈ (⊤ : X.Opens) := trivial
    rw [← hcov, Opens.mem_iSup] at this
    exact this
  obtain ⟨f, hf, hxf⟩ := (hV i).exists_basicOpen_le (V := U) ⟨x, hx⟩ hi
  exact Opens.mem_iSup.mpr ⟨⟨i, f, hf⟩, hxf⟩

include hV hcov in
/-- **The points are small.** -/
theorem small_of_affineCover : Small.{v} X := by
  refine small_of_surjective (f := fun p : Σ i, PrimeSpectrum Γ(X, V i) => (hV p.1).fromSpec p.2) (fun x => ?_)
  obtain ⟨i, hi⟩ : ∃ i, x ∈ V i := by
    have : x ∈ (⊤ : X.Opens) := trivial
    rw [← hcov, Opens.mem_iSup] at this
    exact this
  obtain ⟨z, hz⟩ : x ∈ Set.range (hV i).fromSpec := (hV i).range_fromSpec ▸ hi
  exact ⟨⟨i, z⟩, hz⟩

/-- **A scheme with a small cover by affine opens with small rings is the universe lift of a scheme in
`Scheme.{v}`.** -/
theorem mem_essImage_of_affineCover {X : Scheme.{max v w}} {ι : Type*} [Small.{v} ι] (V : ι → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤) [∀ i, Small.{v} Γ(X, V i)] :
    schemeLift.{w, v}.essImage X := by
  have : Small.{v} X := small_of_affineCover V hV hcov
  have : ∀ U : X.Opens, Small.{v} Γ(X, U) := small_sections_of_affineCover V hV hcov
  exact mem_essImage_schemeLift.{w, v} X

/-- A finite-type ring map from a small ring has a small target. -/
theorem small_of_finiteType {A B : CommRingCat.{u}} (φ : A ⟶ B) (h : φ.hom.FiniteType) [Small.{v} A] :
    Small.{v} B := by
  let _ := φ.hom.toAlgebra
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  exact small_of_surjective hg

/-- **A quasi-compact scheme locally of finite type over `Spec R`, `R` small, is the universe lift of a scheme in
`Scheme.{v}`.** -/
theorem mem_essImage_of_finiteType {X : Scheme.{max v w}} {R : CommRingCat.{max v w}} [Small.{v} R]
    (f : X ⟶ Spec R) [LocallyOfFiniteType f] [CompactSpace X] : schemeLift.{w, v}.essImage X := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => (V : Set X))
    (fun V => V.1.isOpen) (fun x _ => by
      obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
  have hΓ : Small.{v} Γ(Spec R, ⊤) := small_map (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toEquiv
  have hsm : ∀ V : t, Small.{v} Γ(X, V.1.1) := fun V =>
    small_of_finiteType _ (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ V.1 (by simp))
  refine mem_essImage_of_affineCover.{w, v} (ι := t) (fun V => V.1.1) (fun V => V.1.2) ?_
  refine top_unique (fun x _ => ?_)
  have hx := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion] at hx
  obtain ⟨V, hV, hxV⟩ := hx
  exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩

end FFUniv
