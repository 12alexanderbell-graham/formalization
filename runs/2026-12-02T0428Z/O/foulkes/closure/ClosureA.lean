import Readings.foulkes
import ComparatorChallenges.FoulkesHowe
import Closure.SymPowIso

/-! # Target O, family O71 (scope document 210): reader A closed against the frozen statement
`OAI.Problem346.canonical_foulkes_howe_surjective` (run 2026-12-02T0428Z).

Reader A writes `Sym^n W` as Mathlib's `SymmetricPower` (`Sym[ℂ]^n W`); the frozen statement writes it as the span of
`n`-fold products in `SymmetricAlgebra ℂ W` (`SymPow n W`). The blocker of run 2026-12-02T0028Z was the missing
identification; `Closure.SymPowIso.symEquiv` supplies it (`⨂ₛ v ↦ ∏ ι (v i)`), and `symCongr` carries it inside the
outer symmetric power. Under `Φ : Sym^b(Sym^a V) ≃ SymPow b (SymPow a V)` (and `Ψ`, the same with `a, b` swapped)
reader A's defining property `IsFoulkesHowe` and the frozen `IsFoulkesMap` correspond (`formula`), so the frozen
existence, surjectivity and uniqueness give reader A's Theorem 1.1. Reader A's `a = 1` case and corollaries have
no frozen statement (recorded coverage gap of O71), so they are not closed here. -/

open scoped TensorProduct
open OAI.Problem346 TargetO.SymPowIso

namespace TargetO.FoulkesA

universe u

/-- The frozen `SymPow n W` is `prodSpan`, as a linear equivalence from `Sym[ℂ]^n W`. -/
noncomputable def eqv (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W] : Sym[ℂ]^n W ≃ₗ[ℂ] SymPow n W :=
  (symEquiv ℂ W n).trans (LinearEquiv.ofEq _ _ rfl)

theorem eqv_tprod {n : ℕ} {W : Type u} [AddCommGroup W] [Module ℂ W] (v : Fin n → W) :
    eqv n W (SymmetricPower.tprod ℂ v) = symMonomial n W v :=
  Subtype.ext (symEquiv_tprod v)

variable (V : Type u) [AddCommGroup V] [Module ℂ V]

/-- `Sym^b (Sym^a V) ≃ SymPow b (SymPow a V)`. -/
noncomputable def Φ (a b : ℕ) : Sym[ℂ]^b (Sym[ℂ]^a V) ≃ₗ[ℂ] SymPow b (SymPow a V) :=
  (symCongr (eqv a V)).trans (eqv b (SymPow a V))

theorem Φ_tt {a b : ℕ} (v : Fin b → Fin a → V) :
    Φ V a b (SymmetricPower.tprod ℂ (fun k => SymmetricPower.tprod ℂ (fun i => v k i))) =
      symMonomial b (SymPow a V) (fun k => symMonomial a V (v k)) := by
  rw [Φ, LinearEquiv.trans_apply, symCongr_tprod]
  simp only [eqv_tprod]

theorem formula (a b : ℕ) (v : Fin b → Fin a → V) :
    Φ V b a (((a.factorial : ℂ)⁻¹) ^ b • ∑ π : Fin b → Equiv.Perm (Fin a),
        SymmetricPower.tprod ℂ (fun i : Fin a => SymmetricPower.tprod ℂ (fun k : Fin b => v k (π k i)))) =
      foulkesFormula a b V v := by
  rw [map_smul, map_sum, inv_pow]
  unfold foulkesFormula
  congr 1
  convert rfl using 2 with π
  exact (Φ_tt V (fun i k => v k (π k i))).symm

theorem closure_A_main (hF : type_of% @canonical_foulkes_howe_surjective.{u}) :
    type_of% @ReaderA.readingMain.{u} := by
  intro V _ _ _ a b ha hb
  obtain ⟨μ₀, hμ₀, hsurj, huniq⟩ := hF V a b ha hb
  let μ : Sym[ℂ]^b (Sym[ℂ]^a V) →ₗ[ℂ] Sym[ℂ]^a (Sym[ℂ]^b V) :=
    (Φ V b a).symm.toLinearMap ∘ₗ μ₀ ∘ₗ (Φ V a b).toLinearMap
  have hμ : ReaderA.IsFoulkesHowe V a b μ := by
    intro v
    simp only [μ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Φ_tt, hμ₀ v]
    rw [LinearEquiv.symm_apply_eq, formula]
  refine ⟨⟨μ, hμ⟩, fun ν hν => ?_⟩
  have hν' : IsFoulkesMap a b V ((Φ V b a).toLinearMap ∘ₗ ν ∘ₗ (Φ V a b).symm.toLinearMap) := by
    intro v
    have h1 : (Φ V a b).symm (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
        SymmetricPower.tprod ℂ (fun k => SymmetricPower.tprod ℂ (fun i => v k i)) := by
      rw [LinearEquiv.symm_apply_eq, Φ_tt]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h1, hν v, formula]
  have hEq := huniq _ hν'
  intro y
  obtain ⟨w, hw⟩ := hsurj (Φ V b a y)
  refine ⟨(Φ V a b).symm w, ?_⟩
  have := congrArg (fun φ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V) => φ w) hEq
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
  rw [hw] at this
  exact (Φ V b a).injective this

end TargetO.FoulkesA

#print axioms TargetO.FoulkesA.closure_A_main
