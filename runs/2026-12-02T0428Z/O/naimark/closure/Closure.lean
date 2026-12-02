import Readings.naimark
import ComparatorChallenges.Naimark

/-! # Target O, family O76 (scope document 297): readers A, B, C closed against the frozen statement
`OAI.NaimarkZFC.main` (run 2026-12-02T0428Z).

Links, each proved here:
* **Tracial state.** The frozen state has `‖τ‖ = 1`; the readers ask `τ 1 = 1`. Faithfulness gives `τ 1 > 0`
  (real), and `(τ 1)⁻¹ • τ` is a faithful tracial state in every reader's sense (`scaled_*`). The readers ask only
  for existence, so `‖τ‖ = τ 1` (true for positive functionals, not in Mathlib) is not needed.
* **Simplicity.** Reader A's closed ideals are sets with the ideal properties: made `TwoSidedIdeal`s by
  `TwoSidedIdeal.mk'` (`simple_A`); readers B and C use `TwoSidedIdeal` as the frozen statement does.
* **Irreducible representations.** Reader A: the frozen definitions verbatim (universes `v`, `w`). Reader B: "some
  `π a ≠ 0`" is `π ≠ 0`, and the intertwining equation is written the other way round. Reader C: unital maps with
  hand-written `*`-homomorphism laws on a nonzero space: packed as a `NonUnitalStarAlgHom`, nonzero because `π 1 = 1`.
* **Not `K(H)`.** Reader A quantifies `H` over a fourth universe `x`, which the frozen statement (tied to `v`)
  does not cover; so the closure proves it from the other clauses, for every universe (`not_iso_compacts`): if a
  multiplicative injective linear `φ : A → B(H)` had range `K(H)`, then `φ 1` fixes every rank-one operator's
  range, so `φ 1 = id` is compact, `H` is finite-dimensional (Riesz), and `A` embeds in `B(H)`: finite-dimensional,
  against the frozen `¬ FiniteDimensional ℂ A`. Readers B and C are closed the same way. -/

open OAI.NaimarkZFC
open scoped ComplexOrder InnerProductSpace

namespace TargetO.Naimark

universe u v w x

section Compacts

variable {A : Type u} [CStarAlgebra A] {H : Type x} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A unital infinite-dimensional algebra is not carried by a multiplicative injective linear map onto the compact
operators of any Hilbert space. -/
theorem not_iso_compacts (hA : ¬ FiniteDimensional ℂ A) (φ : A →ₗ[ℂ] (H →L[ℂ] H))
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hinj : Function.Injective φ)
    (hcpt : ∀ a, IsCompactOperator (φ a)) (hsurj : ∀ T : H →L[ℂ] H, IsCompactOperator T → ∃ a, φ a = T) :
    False := by
  have hone : φ 1 = 1 := by
    ext v
    by_cases hv : v = 0
    · simp [hv]
    let R : H →L[ℂ] H := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v).comp (innerSL ℂ v)
    have hR : IsCompactOperator R :=
      (isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v)).comp_clm
        (innerSL ℂ v)
    obtain ⟨a, ha⟩ := hsurj R hR
    have h1 : φ 1 * R = R := by rw [← ha, ← hmul, one_mul]
    have h2 := congrArg (fun T : H →L[ℂ] H => T v) h1
    simp only [ContinuousLinearMap.mul_apply, R, ContinuousLinearMap.coe_comp', Function.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, map_smul] at h2
    have hne : (⟪v, v⟫_ℂ) ≠ 0 := inner_self_ne_zero.mpr hv
    simpa using smul_right_injective H hne h2
  have hid : IsCompactOperator (id : H → H) := by
    have := hcpt 1
    rw [hone] at this
    exact this
  haveI : FiniteDimensional ℂ H := FiniteDimensional.of_isCompactOperator_id hid
  exact hA (Module.Finite.of_injective φ hinj)

end Compacts

section State

variable {A : Type u} [CStarAlgebra A]

theorem tau_one {τ : A →L[ℂ] ℂ} [Nontrivial A] (h : OAI.NaimarkZFC.IsFaithfulTracialState τ) :
    τ 1 = ((τ 1).re : ℂ) ∧ 0 < (τ 1).re := by
  have h1 := h.1.2 1
  have h2 := h.2.2 1 one_ne_zero
  simp only [star_one, one_mul] at h1 h2
  exact ⟨Complex.ext (by simp) (by simpa using h1.1), h2⟩

/-- The rescaled functional. -/
noncomputable def scaled (τ : A →L[ℂ] ℂ) : A →L[ℂ] ℂ := (τ 1)⁻¹ • τ

theorem scaled_star {τ : A →L[ℂ] ℂ} [Nontrivial A] (h : OAI.NaimarkZFC.IsFaithfulTracialState τ) (a : A) :
    scaled τ (star a * a) = (((τ (star a * a)).re / (τ 1).re : ℝ) : ℂ) := by
  obtain ⟨h1, -⟩ := tau_one h
  have ha : τ (star a * a) = ((τ (star a * a)).re : ℂ) := Complex.ext (by simp) (by simpa using (h.1.2 a).1)
  rw [scaled, ContinuousLinearMap.smul_apply, smul_eq_mul, h1, ha]
  simp only [Complex.ofReal_re, Complex.ofReal_div]
  rw [div_eq_inv_mul]

theorem scaled_one {τ : A →L[ℂ] ℂ} [Nontrivial A] (h : OAI.NaimarkZFC.IsFaithfulTracialState τ) :
    scaled τ 1 = 1 := by
  obtain ⟨h1, h2⟩ := tau_one h
  rw [scaled, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (by rw [h1]; exact_mod_cast h2.ne')

theorem scaled_nonneg {τ : A →L[ℂ] ℂ} [Nontrivial A] (h : OAI.NaimarkZFC.IsFaithfulTracialState τ) (a : A) :
    0 ≤ (τ (star a * a)).re / (τ 1).re :=
  div_nonneg (h.1.2 a).2 (tau_one h).2.le

theorem scaled_pos {τ : A →L[ℂ] ℂ} [Nontrivial A] (h : OAI.NaimarkZFC.IsFaithfulTracialState τ) (a : A)
    (ha : a ≠ 0) : 0 < (τ (star a * a)).re / (τ 1).re :=
  div_pos (h.2.2 a ha) (tau_one h).2

theorem scaled_trace (τ : A →L[ℂ] ℂ) (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (a b : A) :
    scaled τ (a * b) = scaled τ (b * a) := by
  simp only [scaled, ContinuousLinearMap.smul_apply, hτ a b]

end State

/-- The frozen statement's infinite-dimensionality and simplicity give `Nontrivial A`. -/
theorem nontrivial_of {A : Type u} [CStarAlgebra A] (h : IsSimpleCStar A) : Nontrivial A := h.1

/-! ## Reader A -/

theorem simple_A {A : Type u} [CStarAlgebra A] (h : IsSimpleCStar A) : ReaderA.IsSimpleCStar A := by
  refine ⟨h.1, fun I hI => ?_⟩
  obtain ⟨h0, hadd, hneg, hmul, hcl⟩ := hI
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk' I h0 (fun hx hy => hadd _ hx _ hy) (fun hx => hneg _ hx)
    (fun {x y} hy => (hmul y hy x).1) (fun {x y} hx => (hmul x hx y).2)
  have hJ : (J : Set A) = I := by
    ext z; simp [J, TwoSidedIdeal.mem_mk']
  rcases h.2 J (by rw [hJ]; exact hcl) with hb | ht
  · left; rw [← hJ, hb]; ext z; simp
  · right; rw [← hJ, ht]; ext z; simp

theorem closure_A (hF : type_of% @main.{u, v, w}) : type_of% @ReaderA.reading_main.{u, v, w, x} := by
  obtain ⟨A, _, hsimple, hfin, ⟨τ, hτ⟩, huniq, -⟩ := hF
  haveI : Nontrivial A := hsimple.1
  refine ⟨A, inferInstance, hfin, simple_A hsimple, ⟨(scaled τ : A →ₗ[ℂ] ℂ), ⟨⟨fun a => ?_, ?_, ?_⟩, ?_⟩⟩, huniq,
    fun H _ _ _ ⟨φ, hinj, hrange⟩ => ?_⟩
  · show 0 ≤ scaled τ (star a * a)
    rw [scaled_star hτ]; exact_mod_cast scaled_nonneg hτ a
  · exact scaled_one hτ
  · exact scaled_trace τ hτ.2.1
  · intro a ha
    show 0 < scaled τ (star a * a)
    rw [scaled_star hτ]; exact_mod_cast scaled_pos hτ a ha
  · let f : A →ₗ[ℂ] (H →L[ℂ] H) := { toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ }
    refine not_iso_compacts hfin f (map_mul φ) hinj (fun a => ?_) (fun T hT => ?_)
    · have : φ a ∈ Set.range φ := ⟨a, rfl⟩
      rw [hrange] at this; exact this
    · have : T ∈ Set.range φ := by rw [hrange]; exact hT
      exact this

/-! ## Reader B -/

theorem closure_B (hF : type_of% @main.{0, 0, 0}) : type_of% @ReaderB.readingNaimark := by
  obtain ⟨A, _, hsimple, hfin, ⟨τ, hτ⟩, huniq, -⟩ := hF
  haveI : Nontrivial A := hsimple.1
  refine ⟨A, inferInstance, hsimple, hfin, ⟨⟨(scaled τ : A →ₗ[ℂ] ℂ), scaled_one hτ, fun a => ?_,
    scaled_trace τ hτ.2.1, fun a ha => ?_⟩⟩, ?_, fun H _ _ _ ⟨φ, hinj, hrange⟩ => ?_⟩
  · show 0 ≤ scaled τ (star a * a)
    rw [scaled_star hτ]; exact_mod_cast scaled_nonneg hτ a
  · show 0 < scaled τ (star a * a)
    rw [scaled_star hτ]; exact_mod_cast scaled_pos hτ a ha
  · intro H₁ _ _ _ H₂ _ _ _ π₁ π₂ h₁ h₂
    have irr : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), ReaderB.IsIrreducible π → IsIrreducible π := by
      intro H _ _ _ π hπ
      refine ⟨fun h0 => ?_, hπ.2⟩
      obtain ⟨a, ha⟩ := hπ.1
      exact ha (by rw [h0]; rfl)
    obtain ⟨U, hU⟩ := huniq H₁ H₂ π₁ π₂ (irr π₁ h₁) (irr π₂ h₂)
    exact ⟨U, fun a v => (hU a v).symm⟩
  · let f : A →ₗ[ℂ] (H →L[ℂ] H) := { toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ }
    refine not_iso_compacts hfin f (map_mul φ) hinj (fun a => ?_) (fun T hT => ?_)
    · have : φ a ∈ Set.range φ := ⟨a, rfl⟩
      rw [hrange] at this; exact this
    · have : T ∈ Set.range φ := by rw [hrange]; exact hT
      exact this

/-! ## Reader C -/

/-- Reader C's hand-written `*`-homomorphism, packed. -/
def packHom {A : Type} [CStarAlgebra A] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A → (H →L[ℂ] H)) (h : ReaderC.IsStarHom A π) : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun := π
  map_smul' c a := h.2.1 c a
  map_zero' := by
    have := h.1 0 0
    simpa using this
  map_add' := h.1
  map_mul' := h.2.2.1
  map_star' := h.2.2.2

theorem closure_C (hF : type_of% @main.{0, 0, 0}) : type_of% @ReaderC.reading_naimark := by
  obtain ⟨A, _, hsimple, hfin, ⟨τ, hτ⟩, huniq, -⟩ := hF
  haveI : Nontrivial A := hsimple.1
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfin,
    fun I hI => hsimple.2 I hI, ⟨scaled τ, ?_, scaled_one hτ, scaled_trace τ hτ.2.1, fun a ha => ?_⟩, ?_,
    fun H _ _ _ ⟨φ, hφ, hcpt, huniqT⟩ => ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨_, scaled_nonneg hτ b, scaled_star hτ b⟩
  · exact ⟨_, scaled_pos hτ a ha, scaled_star hτ a⟩
  · intro H₁ _ _ _ H₂ _ _ _ π₁ π₂ h₁ h₂
    have irr : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : A → (H →L[ℂ] H)) (hπ : ReaderC.IsIrrep A π), IsIrreducible (packHom π hπ.1) := by
      intro H _ _ _ π hπ
      obtain ⟨hhom, h1, hnt, hinv⟩ := hπ
      refine ⟨fun h0 => ?_, hinv⟩
      obtain ⟨z, hz⟩ := exists_ne (0 : H)
      have : (packHom π hhom) 1 z = z := by
        show π 1 z = z
        rw [h1]; rfl
      rw [h0] at this
      exact hz this.symm
    exact huniq H₁ H₂ _ _ (irr π₁ h₁) (irr π₂ h₂)
  · let f : A →ₗ[ℂ] (H →L[ℂ] H) := { toFun := φ, map_add' := hφ.1, map_smul' := hφ.2.1 }
    refine not_iso_compacts hfin f hφ.2.2.1 (fun a b hab => ?_) hcpt (fun T hT => (huniqT T hT).exists)
    have hT := hcpt a
    obtain ⟨c, -, hc⟩ := huniqT (φ a) hT
    exact (hc a rfl).trans (hc b hab.symm).symm

end TargetO.Naimark

#print axioms TargetO.Naimark.closure_A
#print axioms TargetO.Naimark.closure_B
#print axioms TargetO.Naimark.closure_C
