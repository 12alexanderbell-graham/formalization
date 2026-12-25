import Mathlib

/-!
# Every global function field is countable, hence lives in universe 0 up to isomorphism (general tool)

Run 2026-12-25T0027Z, piece (v1) of `../UNIVERSE_ROUTE.md`, first half. Mathlib only.

* `countable_polynomial`, `countable_ratFunc`: over a countable field `F`, `F[X]` and `F(X)` are countable;
* `countable_of_finite`: a finite extension of a countable field is countable;
* **`countable_functionField`**: reader A's global function field `K` (`[FunctionField Fq K]`, `Fq` finite) is
  countable, so `Small.{0} K` and `Shrink.ringEquiv : Shrink.{0} K ≃+* K` move it to `Type`.
-/

universe u

open Polynomial

namespace FFUniv

theorem countable_polynomial (F : Type u) [CommRing F] [Countable F] : Countable F[X] :=
  Function.Injective.countable (f := Polynomial.toFinsupp) (fun _ _ h => Polynomial.toFinsupp_inj.mp h)

theorem countable_ratFunc (F : Type u) [Field F] [Countable F] : Countable (RatFunc F) := by
  have := countable_polynomial F
  have hs : Function.Surjective (fun p : F[X] × F[X] =>
      (algebraMap F[X] (RatFunc F) p.1) / (algebraMap F[X] (RatFunc F) p.2)) := by
    intro z
    obtain ⟨x, y, -, h⟩ := IsFractionRing.div_surjective (A := F[X]) z
    exact ⟨(x, y), h⟩
  exact hs.countable

theorem countable_of_finite (F K : Type*) [Field F] [Countable F] [AddCommGroup K] [Module F K]
    [Module.Finite F K] : Countable K := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' F K
  exact hf.countable

/-- **A global function field is countable.** -/
theorem countable_functionField (Fq K : Type u) [Field Fq] [Finite Fq] [Field K] [Algebra (RatFunc Fq) K]
    [FunctionField Fq K] : Countable K := by
  have := countable_ratFunc Fq
  exact countable_of_finite (RatFunc Fq) K

theorem small_functionField (Fq K : Type u) [Field Fq] [Finite Fq] [Field K] [Algebra (RatFunc Fq) K]
    [FunctionField Fq K] : Small.{0} K :=
  have := countable_functionField Fq K
  Countable.toSmall K

/-- **Reader A's setting lowered to universe 0**: a finite field `Fq₀`, a global function field `K₀` over it with
reader A's instance package, and ring isomorphisms to `Fq`, `K` compatible with the algebra maps. -/
structure Lowered (Fq K : Type u) [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K] where
  Fq0 : Type
  K0 : Type
  [fieldF : Field Fq0]
  [finiteF : Finite Fq0]
  [fieldK : Field K0]
  [alg : Algebra Fq0 K0]
  [algR : Algebra (RatFunc Fq0) K0]
  [tower : IsScalarTower Fq0 (RatFunc Fq0) K0]
  [ff : FunctionField Fq0 K0]
  eF : Fq0 ≃+* Fq
  eK : K0 ≃+* K
  comm : ∀ a : Fq0, eK (algebraMap Fq0 K0 a) = algebraMap Fq K (eF a)

attribute [instance] Lowered.fieldF Lowered.finiteF Lowered.fieldK Lowered.alg Lowered.algR Lowered.tower Lowered.ff

/-- **Every global function field (reader A's package, any universe) is lowered to universe 0.** -/
noncomputable def lower (Fq K : Type u) [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K] : Lowered Fq K := by
  have := small_functionField Fq K
  have : Small.{0} Fq := Countable.toSmall Fq
  let eF : Shrink.{0} Fq ≃+* Fq := Shrink.ringEquiv Fq
  let eK : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  let rF : RatFunc (Shrink.{0} Fq) ≃+* RatFunc Fq := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv eF)
  letI : Algebra (Shrink.{0} Fq) (Shrink.{0} K) := (eK.symm.toRingHom.comp ((algebraMap Fq K).comp eF.toRingHom)).toAlgebra
  letI : Algebra (RatFunc (Shrink.{0} Fq)) (Shrink.{0} K) :=
    (eK.symm.toRingHom.comp ((algebraMap (RatFunc Fq) K).comp rF.toRingHom)).toAlgebra
  have hr : ∀ a : Shrink.{0} Fq, rF (algebraMap (Shrink.{0} Fq) (RatFunc (Shrink.{0} Fq)) a) =
      algebraMap Fq (RatFunc Fq) (eF a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply (Shrink.{0} Fq) (Shrink.{0} Fq)[X] (RatFunc (Shrink.{0} Fq)),
      IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq)]
    change IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv eF)
      (algebraMap (Shrink.{0} Fq)[X] (RatFunc (Shrink.{0} Fq)) _) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    simp [Polynomial.algebraMap_eq]
  haveI : IsScalarTower (Shrink.{0} Fq) (RatFunc (Shrink.{0} Fq)) (Shrink.{0} K) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hr]
    rw [← IsScalarTower.algebraMap_apply]
  haveI : FunctionField (Shrink.{0} Fq) (Shrink.{0} K) :=
    Module.Finite.of_equiv_equiv rF.symm eK.symm (by ext z; simp [RingHom.algebraMap_toAlgebra])
  exact { Fq0 := Shrink.{0} Fq, K0 := Shrink.{0} K, eF := eF, eK := eK,
          comm := fun a => by simp [RingHom.algebraMap_toAlgebra] }

/-- Reader A's `hconst` moves to the lowered field. -/
theorem Lowered.hconst {Fq K : Type u} [Field Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
    (L : Lowered Fq K) (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range) :
    ∀ x : L.K0, IsAlgebraic L.Fq0 x → x ∈ (algebraMap L.Fq0 L.K0).range := by
  intro x hx
  have hx' : IsAlgebraic Fq (L.eK x) := by
    obtain ⟨p, hp0, hp⟩ := hx
    refine ⟨p.map L.eF.toRingHom, (Polynomial.map_ne_zero_iff L.eF.injective).mpr hp0, ?_⟩
    have h := congrArg L.eK hp
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at h
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_map_eq_of_injective L.eF.injective]
    simpa [map_mul, map_pow, L.comm] using h
  obtain ⟨a, ha⟩ := hconst _ hx'
  refine ⟨L.eF.symm a, L.eK.injective ?_⟩
  rw [L.comm, RingEquiv.apply_symm_apply, ha]

end FFUniv
