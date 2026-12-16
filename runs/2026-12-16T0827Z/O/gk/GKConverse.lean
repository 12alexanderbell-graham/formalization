import Mathlib
import Readings.PadicB
import ComparatorChallenges.PadicLogarithms
import Closure.PadicLogBridge

/-!
# Gross–Kuz'min: reader B ⇒ frozen statement (run 2026-12-16T0827Z)

`gross_kuzmin_of_B` derives the frozen `grossKuzmin_localNormLog` from reader B's
`reading_gross_kuzmin`. No rationality theorem is needed: B's span equality puts every
local-norm-logarithm vector of a p-unit into the image of `ℚ_[p]`, which pins down the frozen
`epsilon`-defined `logNorm`. The remaining ingredients are
* the frozen `if` condition is B's `Induces` with the iff flipped, and `logp = PadicComplex.log`
  (`TargetO.PadicLog.logB_eq_log`);
* the units of `𝓞_F[1/p]` (frozen) are exactly B's `IsPUnit` elements of `Fˣ`.
-/

namespace TargetO.PadicGK

open NumberField IsDedekindDomain

section PUnits

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]

/-- The frozen ring of `p`-integers `𝓞_F[1/p]`. -/
abbrev PInt : Subalgebra (𝓞 F) F := Algebra.adjoin (𝓞 F) {(p : F)⁻¹}

/-- Units of `𝓞_F[1/p]` as units of `F`. -/
noncomputable abbrev toF : (PInt p F)ˣ →* Fˣ :=
  Units.map (PInt p F).val.toRingHom.toMonoidHom

omit [Fact p.Prime] in
lemma valuation_p (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∉ v.asIdeal) :
    v.valuation F (p : F) = 1 := by
  rw [show (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) from (map_natCast _ p).symm]
  exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hv

omit [Fact p.Prime] in
lemma valuation_le_one_of_mem (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∉ v.asIdeal)
    {a : F} (ha : a ∈ PInt p F) : v.valuation F a ≤ 1 := by
  refine Algebra.adjoin_induction (p := fun x _ => v.valuation F x ≤ 1) ?_ ?_ ?_ ?_ ha
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [map_inv₀, valuation_p p F v hv, inv_one]
  · intro r
    exact HeightOneSpectrum.valuation_le_one (K := F) v r
  · intro x y _ _ hx hy
    exact Valuation.map_add_le _ hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_le_one' hx hy

omit [Fact p.Prime] in
lemma isPUnit_toF (u : (PInt p F)ˣ) : ReaderPadicB.IsPUnit p F (toF p F u) := by
  intro v hv
  have h1 := valuation_le_one_of_mem p F v hv (u : PInt p F).2
  have h2 := valuation_le_one_of_mem p F v hv ((u⁻¹ : (PInt p F)ˣ) : PInt p F).2
  have hmul : v.valuation F ((u : PInt p F) : F) *
      v.valuation F (((u⁻¹ : (PInt p F)ˣ) : PInt p F) : F) = 1 := by
    rw [← map_mul]
    have : ((u : PInt p F) : F) * (((u⁻¹ : (PInt p F)ˣ) : PInt p F) : F) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
    rw [this, map_one]
  show v.valuation F ((u : PInt p F) : F) = 1
  refine le_antisymm h1 ?_
  have := mul_le_of_le_one_right' (a := v.valuation F ((u : PInt p F) : F)) h2
  rwa [hmul] at this

lemma mem_of_valuation_le_one (y : F)
    (hy : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ v.asIdeal → v.valuation F y ≤ 1) :
    y ∈ PInt p F := by
  have hp : p.Prime := Fact.out
  have hx : IsAlgebraic ℤ y := IsFractionRing.isAlgebraic_iff ℤ ℚ F |>.mpr (.of_finite ℚ y)
  obtain ⟨m, r, hm, hmr⟩ := hx.exists_nsmul_eq (𝓞 F)
  obtain ⟨e, m', hpm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hcop : ∀ v : HeightOneSpectrum (𝓞 F), (m' : 𝓞 F) ∈ v.asIdeal →
      (p : 𝓞 F) ∉ v.asIdeal := by
    intro v h1 h2
    have hc : IsCoprime (p : ℤ) (m' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm')
    obtain ⟨a, b, hab⟩ := hc
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (((a * p + b * m' : ℤ)) : 𝓞 F) = 1 := by rw [hab]; simp
    rw [← this]
    push_cast
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h2) (v.asIdeal.mul_mem_left _ h1)
  have hint : (p : F) ^ e * y ∈ (algebraMap (𝓞 F) F).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have key : v.valuation F (m' : F) * v.valuation F ((p : F) ^ e * y) ≤ 1 := by
      rw [← map_mul]
      have : (m' : F) * ((p : F) ^ e * y) = algebraMap (𝓞 F) F r := by
        rw [← hmr, nsmul_eq_mul]; push_cast; ring
      rw [this]
      exact HeightOneSpectrum.valuation_le_one (K := F) v r
    by_cases hm'v : (m' : 𝓞 F) ∈ v.asIdeal
    · have hpv := hcop v hm'v
      rw [map_mul, map_pow, valuation_p p F v hpv, one_pow, one_mul]
      exact hy v hpv
    · have : v.valuation F (m' : F) = 1 := by
        rw [show (m' : F) = algebraMap (𝓞 F) F (m' : 𝓞 F) from (map_natCast _ _).symm]
        exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hm'v
      rwa [this, one_mul] at key
  obtain ⟨c, hc⟩ := hint
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hyc : y = ((p : F)⁻¹) ^ e * algebraMap (𝓞 F) F c := by
    rw [hc, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul]
  rw [hyc]
  exact mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
    (Subalgebra.algebraMap_mem _ c)

lemma exists_toF_eq (w : Fˣ) (hw : ReaderPadicB.IsPUnit p F w) :
    ∃ u : (PInt p F)ˣ, toF p F u = w := by
  have h1 : (w : F) ∈ PInt p F :=
    mem_of_valuation_le_one p F _ (fun v hv => (hw v hv).le)
  have h2 : ((w⁻¹ : Fˣ) : F) ∈ PInt p F :=
    mem_of_valuation_le_one p F _ (fun v hv => by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hw v hv, inv_one])
  refine ⟨⟨⟨w, h1⟩, ⟨_, h2⟩, Subtype.ext ?_, Subtype.ext ?_⟩, Units.ext rfl⟩
  · simp
  · simp

end PUnits

section Places

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]

open Classical in
/-- The frozen local-norm sum is reader B's `localNormLog`. -/
lemma frozen_sum_eq (u : Fˣ)
    (v : OAI.NumberTheory.Transcendence.PadicLogarithms.PrimeAbove F p) :
    (∑ᶠ σ : F →+* ℂ_[p],
        if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
          PadicComplex.log (σ u)
        else 0) = ReaderPadicB.localNormLog p F u v := by
  rw [finsum_eq_sum_of_fintype, ReaderPadicB.localNormLog, Finset.sum_filter,
    TargetO.PadicLog.logB_eq_log p]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : (∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal) ↔
      ReaderPadicB.Induces p F σ v.1 :=
    forall_congr' fun a => Iff.comm
  by_cases h : ReaderPadicB.Induces p F σ v.1
  · rw [if_pos h, if_pos (hiff.2 h)]
  · rw [if_neg h, if_neg (mt hiff.1 h)]

end Places

open Classical in
theorem gross_kuzmin_of_B (hr : type_of% @ReaderPadicB.reading_gross_kuzmin) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog := by
  intro F _ _ p _ x logNorm
  have hB := hr p F
  let L : (OAI.NumberTheory.Transcendence.PadicLogarithms.PrimeAbove F p → ℚ_[p]) →ₗ[ℚ_[p]]
      (ReaderPadicB.SpPlaces p F → ℂ_[p]) :=
    { toFun := fun z v => algebraMap ℚ_[p] ℂ_[p] (z v)
      map_add' := fun a b => by funext v; simp
      map_smul' := fun c a => by funext v; simp [Algebra.smul_def] }
  have hL : ∀ z, L z = fun v => algebraMap ℚ_[p] ℂ_[p] (z v) := fun z => rfl
  have hLinj : Function.Injective L := fun a b h =>
    funext fun v => (algebraMap ℚ_[p] ℂ_[p]).injective (congrFun h v)
  -- for a B-p-unit, B's span equality makes the local-norm vector rational
  have key : ∀ w : Fˣ, ReaderPadicB.IsPUnit p F w →
      L (logNorm (w : F)) = fun v => ReaderPadicB.localNormLog p F w v := by
    intro w hw
    have hmem : (fun v : ReaderPadicB.SpPlaces p F => ReaderPadicB.localNormLog p F w v) ∈
        (Submodule.span ℚ_[p] (Set.range fun u : {u : Fˣ // ReaderPadicB.IsPUnit p F u} =>
          (fun v : ReaderPadicB.SpPlaces p F => ReaderPadicB.localNormLog p F u.1 v)) :
          Set (ReaderPadicB.SpPlaces p F → ℂ_[p])) :=
      Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
    rw [hB] at hmem
    obtain ⟨z, -, hz⟩ := hmem
    funext v
    have hzv : algebraMap ℚ_[p] ℂ_[p] (z v) = ReaderPadicB.localNormLog p F w v :=
      (congrFun hz v).symm
    have hspec : algebraMap ℚ_[p] ℂ_[p] (logNorm (w : F) v) =
        ∑ᶠ σ : F →+* ℂ_[p],
          if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
            PadicComplex.log (σ (w : F))
          else 0 :=
      Classical.epsilon_spec (p := fun y => algebraMap ℚ_[p] ℂ_[p] y =
        ∑ᶠ σ : F →+* ℂ_[p],
          if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
            PadicComplex.log (σ (w : F))
          else 0) ⟨z v, hzv.trans (frozen_sum_eq p F w v).symm⟩
    exact hspec.trans (frozen_sum_eq p F w v)
  have hrange : L '' Set.range (fun u : (PInt p F)ˣ => logNorm ((u : PInt p F) : F)) =
      Set.range (fun u : {u : Fˣ // ReaderPadicB.IsPUnit p F u} =>
        (fun v : ReaderPadicB.SpPlaces p F => ReaderPadicB.localNormLog p F u.1 v)) := by
    rw [← Set.range_comp]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨_, isPUnit_toF p F u⟩, (key _ (isPUnit_toF p F u)).symm⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      obtain ⟨u, hu⟩ := exists_toF_eq p F w hw
      refine ⟨u, ?_⟩
      have hw' : ((u : PInt p F) : F) = (w : F) := congrArg Units.val hu
      show L (logNorm ((u : PInt p F) : F)) = _
      rw [hw']
      exact key w hw
  have hspan : (Submodule.span ℚ_[p]
      (Set.range (fun u : (PInt p F)ˣ => logNorm ((u : PInt p F) : F)))).map L =
      Submodule.span ℚ_[p] (Set.range fun u : {u : Fˣ // ReaderPadicB.IsPUnit p F u} =>
        (fun v : ReaderPadicB.SpPlaces p F => ReaderPadicB.localNormLog p F u.1 v)) := by
    rw [Submodule.map_span, hrange]
  have hiff : ∀ y, y ∈ Submodule.span ℚ_[p]
      (Set.range (fun u : (PInt p F)ˣ => logNorm ((u : PInt p F) : F))) ↔
      L y ∈ (Submodule.span ℚ_[p]
      (Set.range (fun u : (PInt p F)ˣ => logNorm ((u : PInt p F) : F)))).map L := by
    intro y
    refine ⟨Submodule.mem_map_of_mem, fun h => ?_⟩
    obtain ⟨y', hy', hyy⟩ := (Submodule.mem_map).1 h
    rwa [← hLinj hyy]
  refine (hiff x).trans ?_
  rw [hspan, ← SetLike.mem_coe, hB]
  constructor
  · rintro ⟨z, hz0, hxz⟩
    have : x = z := hLinj (hxz.trans (hL z).symm)
    rw [this]
    exact hz0
  · intro hx
    exact ⟨x, hx, rfl⟩

end TargetO.PadicGK

#print axioms TargetO.PadicGK.gross_kuzmin_of_B
