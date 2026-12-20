import Mathlib
import Closure.BSDPointCount
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
/-!
# Local polynomial of an integral Weierstrass model at a prime not dividing its discriminant
(run 2026-12-20T1227Z; row O176, BSD closures; a general tool for any integral model with unit discriminant)

For `W : WeierstrassCurve ℤ` and a prime `p` with `¬ (p : ℤ) ∣ W.Δ`, Mathlib's local polynomial of `W` over `ℚ_[p]`
(`localPolynomial` takes a minimal model chosen by `minimal`) is `1 - a X + p X²` with
`a = p + 1 - #(W mod p)(𝔽_p)`. Route: `W ⊗ ℤ_[p]` is a model of `W ⊗ ℚ_[p]` in the sense of OpenAI's library
(`IsModel`: isomorphic over ℚ_[p], `Economical` because its discriminant is a unit), so OpenAI's
`IsModel.localPair_eq` and `localPolynomial_eq` give the polynomial from the reduction of `W ⊗ ℤ_[p]`, whose `redPair`
is `(#k + 1 - #W(k), #k)` since its discriminant is nonzero; then `k = 𝔽_p`.
-/
namespace BSDClosure
open WeierstrassCurve Polynomial OAI.NumberTheory.Transcendence.Modularity

variable (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]

lemma map_comp_int {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (W.map (Int.castRingHom A)).map f = W.map (Int.castRingHom B) := by
  rw [WeierstrassCurve.map_map]; congr 1; exact RingHom.ext_int _ _

lemma norm_Δ_eq_one (h : ¬ (p : ℤ) ∣ W.Δ) : ‖((W.Δ : ℤ) : ℤ_[p])‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => h ((PadicInt.norm_int_lt_one_iff_dvd _).1 hlt))

/-- `W ⊗ ℤ_[p]` is economical: an integral model isomorphic to it over `ℚ_[p]` has `u⁻¹` integral. -/
lemma economical (h : ¬ (p : ℤ) ∣ W.Δ) :
    EC.Economical ℚ_[p] (W.map (Int.castRingHom ℤ_[p])) := by
  intro v N hv
  have hΔ := congrArg WeierstrassCurve.Δ hv
  rw [variableChange_Δ, map_Δ, map_Δ, map_Δ] at hΔ
  -- `u⁻¹ ^ 12 * Δ_M = Δ_N` in `ℚ_[p]`, with `‖Δ_M‖ = 1` and `‖Δ_N‖ ≤ 1`
  have hM : ‖(algebraMap ℤ_[p] ℚ_[p]) ((Int.castRingHom ℤ_[p]) W.Δ)‖ = 1 := by
    rw [PadicInt.algebraMap_apply, PadicInt.padic_norm_e_of_padicInt]; simpa using norm_Δ_eq_one W p h
  have hN : ‖(algebraMap ℤ_[p] ℚ_[p]) N.Δ‖ ≤ 1 := by
    rw [PadicInt.algebraMap_apply, PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.norm_le_one _
  have hu : ‖((v.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
    have h12 : ‖((v.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ^ 12 ≤ 1 := by
      have := congrArg norm hΔ
      rw [norm_mul, norm_pow, hM, mul_one] at this
      rw [this]; exact hN
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h12
  exact ⟨⟨_, hu⟩, rfl⟩

theorem isElliptic_ℚp (h : ¬ (p : ℤ) ∣ W.Δ) : (W.map (Int.castRingHom ℚ_[p])).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ]
  refine isUnit_iff_ne_zero.2 ?_
  intro h0
  apply h
  have h1 : ((W.Δ : ℤ) : ℚ_[p]) = 0 := h0
  have : W.Δ = 0 := by exact_mod_cast h1
  rw [this]; exact dvd_zero _

lemma isModel (h : ¬ (p : ℤ) ∣ W.Δ) :
    EC.IsModel (R := ℤ_[p]) (K := ℚ_[p]) (W.map (Int.castRingHom ℚ_[p])) (W.map (Int.castRingHom ℤ_[p])) :=
  EC.IsModel.mk ⟨1, by rw [one_smul, map_comp_int]⟩ (economical W p h)

/-- The reduction of `W ⊗ ℤ_[p]` is `W` mapped to the residue field. -/
lemma reduction_eq :
    (W.map (Int.castRingHom ℤ_[p])).map (IsLocalRing.residue ℤ_[p]) =
      W.map (Int.castRingHom (IsLocalRing.ResidueField ℤ_[p])) := map_comp_int W _

lemma card_residueField : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

omit hp in
lemma Δ_ne_zero_mod {k : Type*} [Field k] (f : ℤ →+* k) (hf : (RingHom.ker f) = Ideal.span {(p : ℤ)})
    (h : ¬ (p : ℤ) ∣ W.Δ) : (W.map f).Δ ≠ 0 := by
  rw [map_Δ]; intro h0
  have : W.Δ ∈ RingHom.ker f := h0
  rw [hf, Ideal.mem_span_singleton] at this; exact h this

omit hp in
/-- The number of points does not change under a ring isomorphism of the field. -/
lemma card_point_congr {k k' : Type*} [Field k] [Field k'] [Finite k] (e : k ≃+* k')
    (hΔ : (W.map (Int.castRingHom k)).Δ ≠ 0) :
    Nat.card (W.map (Int.castRingHom k)).toAffine.Point = Nat.card (W.map (Int.castRingHom k')).toAffine.Point := by
  have : Finite k' := Finite.of_equiv k e.toEquiv
  have hΔ' : (W.map (Int.castRingHom k')).Δ ≠ 0 := by
    rw [← map_comp_int W (e : k →+* k'), map_Δ]; exact (_root_.map_ne_zero e).2 hΔ
  rw [card_point _ hΔ, card_point _ hΔ']
  congr 1
  refine Nat.card_congr
    { toFun := fun xy => ⟨(e xy.1.1, e xy.1.2), ?_⟩
      invFun := fun xy => ⟨(e.symm xy.1.1, e.symm xy.1.2), ?_⟩
      left_inv := fun xy => by ext <;> simp
      right_inv := fun xy => by ext <;> simp }
  · have h := (WeierstrassCurve.Affine.map_equation (W.map (Int.castRingHom k)).toAffine (f := (e : k →+* k'))
      e.injective xy.1.1 xy.1.2).2 xy.2
    simpa only [WeierstrassCurve.Affine.map, map_comp_int, RingEquiv.coe_toRingHom, RingHom.coe_coe] using h
  · have h := xy.2
    have h2 := (WeierstrassCurve.Affine.map_equation (W.map (Int.castRingHom k)).toAffine (f := (e : k →+* k'))
      e.injective (e.symm xy.1.1) (e.symm xy.1.2))
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h2
    rw [← h2]
    simpa only [WeierstrassCurve.Affine.map, map_comp_int] using h

/-- **Local polynomial at a prime not dividing the discriminant of an integral model.** -/
theorem localPolynomial_good (h : ¬ (p : ℤ) ∣ W.Δ) :
    letI := isElliptic_ℚp W p h
    localPolynomial ℤ_[p] (W.map (Int.castRingHom ℚ_[p])) =
      1 - C ((p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point) * X + C (p : ℤ) * X ^ 2 := by
  let _ := isElliptic_ℚp W p h
  rw [EC.localPolynomial_eq, (isModel W p h).localPair_eq, reduction_eq]
  have hk : IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  have hΔk : (W.map (Int.castRingHom (IsLocalRing.ResidueField ℤ_[p]))).Δ ≠ 0 := by
    rw [← map_comp_int W (hk.symm : ZMod p →+* _), map_Δ]
    refine (_root_.map_ne_zero _).2 ?_
    rw [map_Δ]; intro h0; apply h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) := Finite.of_equiv _ hk.symm.toEquiv
  rw [EC.redPair, if_pos hΔk, card_residueField, card_point_congr W hk hΔk]

/-- `W ⊗ ℤ_[p]` is a model over `ℤ_[p]` of every curve `E` over `ℚ` with `φ • E = W ⊗ ℚ`. -/
lemma isModel_of_iso (E : WeierstrassCurve ℚ) (φ : VariableChange ℚ) (hW : φ • E = W.baseChange ℚ)
    (h : ¬ (p : ℤ) ∣ W.Δ) :
    EC.IsModel (R := ℤ_[p]) (K := ℚ_[p]) (E.baseChange ℚ_[p]) (W.map (Int.castRingHom ℤ_[p])) := by
  refine EC.IsModel.mk ⟨φ.map (algebraMap ℚ ℚ_[p]), ?_⟩ (economical W p h)
  rw [map_comp_int, WeierstrassCurve.baseChange, map_variableChange, hW, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_map]
  congr 1

lemma isElliptic_baseChange (E : WeierstrassCurve ℚ) [E.IsElliptic] : (E.baseChange ℚ_[p]).IsElliptic :=
  ⟨by rw [WeierstrassCurve.baseChange, map_Δ]; exact E.isUnit_Δ.map _⟩

/-- **Local polynomial of a curve over `ℚ` at a prime not dividing the discriminant of an integral model `W` of it**:
`1 - a X + p X²` with `a = p + 1 - #(W mod p)(𝔽_p)`. -/
theorem localPolynomial_of_iso (E : WeierstrassCurve ℚ) [E.IsElliptic] (φ : VariableChange ℚ)
    (hW : φ • E = W.baseChange ℚ) (h : ¬ (p : ℤ) ∣ W.Δ) :
    localPolynomial ℤ_[p] (E.baseChange ℚ_[p]) =
      1 - C ((p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point) * X + C (p : ℤ) * X ^ 2 := by
  have := isElliptic_baseChange p E
  rw [EC.localPolynomial_eq, (isModel_of_iso W p E φ hW h).localPair_eq, reduction_eq]
  have hk : IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  have hΔk : (W.map (Int.castRingHom (IsLocalRing.ResidueField ℤ_[p]))).Δ ≠ 0 := by
    rw [← map_comp_int W (hk.symm : ZMod p →+* _), map_Δ]
    refine (_root_.map_ne_zero _).2 ?_
    rw [map_Δ]; intro h0; apply h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) := Finite.of_equiv _ hk.symm.toEquiv
  rw [EC.redPair, if_pos hΔk, card_residueField, card_point_congr W hk hΔk]

end BSDClosure
