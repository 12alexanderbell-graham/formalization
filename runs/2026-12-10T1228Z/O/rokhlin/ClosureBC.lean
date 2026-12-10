import Mathlib
import Readings.Rokhlin
import ComparatorChallenges.Rokhlin

/-! # Target O, family O43 (Rokhlin's multiple mixing): closures of the remaining readings (run 2026-12-10T1228Z).
Frozen statement taken with `type_of%`, never retyped. Closed from the frozen `mixing_all_finite_orders`
(k ≥ 3; gaps in ℕ+ along `atTop`; mixing along `comap natAbs atTop`):
* `ReaderA.reading_thm_1_1_every_order`, `ReaderB.reading_thm_1_1_mixing_of_every_order`,
  `ReaderC.reading_mixing_every_order` (order k ≥ 2, free integer times t₁ < ⋯ < t_k, min gap → ∞): k = 2 is the
  mixing hypothesis itself (`mix2`), k ≥ 3 the frozen statement; the free first time t₁ is removed by
  measure preservation of `T^{t₁}` (`measure_shift`), and the gaps of `t` are the frozen statement's ℕ+ gaps
  (`layout_gapsOf`, a telescoping sum).
* `ReaderB.reading_thm_1_1_explicit` (ε–N with `toReal`), `ReaderC.reading_thm_1_1` (`Equiv.Perm Ω` with measurable
  inverse, packaged as a `MeasurableEquiv` whose underlying permutation is `T` by definition).
Readers B and C state mixing along `cofinite`; `comap natAbs atTop ≤ cofinite`, so their hypothesis gives the
frozen one. -/

namespace TargetO.RokhlinBC

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

/-! ## Filters and gaps -/

theorem abs_le_natAbs : comap Int.natAbs (atTop : Filter ℕ) ≤ comap (fun n : ℤ => |n|) atTop := by
  have : (fun n : ℤ => |n|) = (fun m : ℕ => (m : ℤ)) ∘ Int.natAbs :=
    funext fun n => Int.abs_eq_natAbs n
  rw [this, ← comap_comap]
  exact comap_mono tendsto_natCast_atTop_atTop.le_comap

theorem natAbs_le_cofinite : comap Int.natAbs (atTop : Filter ℕ) ≤ (cofinite : Filter ℤ) := by
  rw [← Nat.cofinite_eq_atTop]
  exact comap_cofinite_le _

/-- Gaps as positive naturals. -/
def toGaps {j : ℕ} (n : Fin j → ℕ) : Fin j → ℕ+ := fun i => Nat.toPNat' (n i)

theorem toGaps_tendsto' (j : ℕ) :
    Tendsto (@toGaps j) (⨅ M : ℕ, 𝓟 {n : Fin j → ℕ | ∀ i, 0 < n i ∧ M ≤ n i}) atTop := by
  rw [tendsto_atTop]
  intro g0
  refine mem_iInf_of_mem (∑ i, (g0 i : ℕ)) (mem_principal.2 ?_)
  intro n hn i
  show g0 i ≤ Nat.toPNat' (n i)
  rw [← PNat.coe_le_coe, Nat.toPNat'_coe, if_pos (hn i).1]
  exact (Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hn i).2

theorem layout_toGaps {k : ℕ} (n : Fin (k - 1) → ℕ) (hpos : ∀ i, 0 < n i) (j : Fin k) :
    OAI.Rokhlin.layoutTime (toGaps n) j = ∑ i : Fin (k - 1) with i.val < j.val, n i := by
  unfold OAI.Rokhlin.layoutTime
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [toGaps, Nat.toPNat'_coe, hpos l]

/-- The consecutive gaps of an integer tuple, as positive naturals. -/
def gapsOf {k : ℕ} (t : Fin k → ℤ) : Fin (k - 1) → ℕ+ :=
  fun i => Nat.toPNat' (t ⟨i.val + 1, by have := i.2; omega⟩ - t ⟨i.val, by have := i.2; omega⟩).toNat

theorem layout_gapsOf {k : ℕ} (t : Fin k → ℤ) (ht : ∀ i j : Fin k, j.val = i.val + 1 → 1 ≤ t j - t i)
    (i : Fin k) :
    ((OAI.Rokhlin.layoutTime (gapsOf t) i : ℕ) : ℤ) = t i - t ⟨0, by have := i.2; omega⟩ := by
  classical
  set F : ℕ → ℤ := fun j => if h : j < k then t ⟨j, h⟩ else 0 with hF
  have hd : ∀ j : Fin (k - 1), (((gapsOf t j : ℕ+) : ℕ) : ℤ) = F (j.val + 1) - F j.val := by
    intro j
    have h1 : j.val + 1 < k := by have := j.2; omega
    have h0 : j.val < k := by have := j.2; omega
    have hpos := ht ⟨j.val, h0⟩ ⟨j.val + 1, h1⟩ rfl
    simp only [gapsOf, hF, dif_pos h1, dif_pos h0, Nat.toPNat'_coe]
    rw [if_pos (by omega), Int.toNat_of_nonneg (by omega)]
  unfold OAI.Rokhlin.layoutTime
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun j _ => by rw [hd j]]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then F (j + 1) - F j else 0), ← Finset.sum_filter]
  rw [show (Finset.range (k - 1)).filter (· < i.val) = Finset.range i.val by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := i.2; omega]
  rw [Finset.sum_range_sub]
  have h0 : 0 < k := by have := i.2; omega
  simp only [hF, dif_pos i.2, dif_pos h0]

/-! ## Measure preservation of integer powers -/

section core

variable {Ω : Type u} [MeasurableSpace Ω]

theorem measure_pow_preimage {μ : Measure Ω} {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    (n : ℤ) (s : Set Ω) : μ (⇑((T.toEquiv : Equiv.Perm Ω) ^ n) ⁻¹' s) = μ s := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.coe_mul, Set.preimage_comp]
    exact (hT.measure_preimage_equiv _).trans ih
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.coe_mul, Set.preimage_comp]
    exact ((hT.symm T).measure_preimage_equiv _).trans ih

theorem timeMap_add (T : Ω ≃ᵐ Ω) (a b : ℤ) :
    OAI.Rokhlin.timeMap T (a + b) = OAI.Rokhlin.timeMap T a ∘ OAI.Rokhlin.timeMap T b := by
  unfold OAI.Rokhlin.timeMap
  rw [zpow_add, Equiv.Perm.coe_mul]

theorem measure_shift {μ : Measure Ω} {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) {k : ℕ}
    (A : Fin k → Set Ω) (t : Fin k → ℤ) (c : ℤ) :
    μ (⋂ i, OAI.Rokhlin.timeMap T (t i) ⁻¹' A i)
      = μ (⋂ i, OAI.Rokhlin.timeMap T (t i - c) ⁻¹' A i) := by
  have : (⋂ i, OAI.Rokhlin.timeMap T (t i) ⁻¹' A i)
      = OAI.Rokhlin.timeMap T c ⁻¹' (⋂ i, OAI.Rokhlin.timeMap T (t i - c) ⁻¹' A i) := by
    rw [Set.preimage_iInter]
    refine Set.iInter_congr fun i => ?_
    rw [← Set.preimage_comp, ← timeMap_add, sub_add_cancel]
  rw [this]
  exact measure_pow_preimage hT c _

/-! ## From the frozen form to uniform forms -/

theorem uniform {μ : Measure Ω} {T : Ω ≃ᵐ Ω} {k : ℕ} (hk : OAI.Rokhlin.MixingOfOrder μ T k)
    (A : Fin k → Set Ω) (hA : ∀ i, MeasurableSet (A i)) {U : Set ℝ≥0∞}
    (hU : U ∈ 𝓝 (∏ i, μ (A i))) :
    ∃ N : ℕ, ∀ g : Fin (k - 1) → ℕ+, (∀ i, N ≤ (g i : ℕ)) →
      μ (⋂ i : Fin k, OAI.Rokhlin.timeMap T (OAI.Rokhlin.layoutTime g i : ℤ) ⁻¹' A i) ∈ U := by
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 (hk A hA hU)
  refine ⟨∑ i, (a i : ℕ), fun g hg => ha g fun i => ?_⟩
  rw [← PNat.coe_le_coe]
  exact (Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hg i)

theorem free_form {μ : Measure Ω} {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) {k : ℕ}
    (hk : OAI.Rokhlin.MixingOfOrder μ T k) (hk1 : 1 ≤ k)
    (A : Fin k → Set Ω) (hA : ∀ i, MeasurableSet (A i)) {U : Set ℝ≥0∞}
    (hU : U ∈ 𝓝 (∏ i, μ (A i))) :
    ∃ N : ℕ, ∀ t : Fin k → ℤ, (∀ i j : Fin k, j.val = i.val + 1 → (N : ℤ) ≤ t j - t i) →
      μ (⋂ i, OAI.Rokhlin.timeMap T (t i) ⁻¹' A i) ∈ U := by
  obtain ⟨N, hN⟩ := uniform hk A hA hU
  refine ⟨max N 1, fun t ht => ?_⟩
  have ht1 : ∀ i j : Fin k, j.val = i.val + 1 → 1 ≤ t j - t i := fun i j h =>
    le_trans (by push_cast; omega) (ht i j h)
  rw [measure_shift hT A t (t ⟨0, by omega⟩)]
  have hset : (⋂ i, OAI.Rokhlin.timeMap T (t i - t ⟨0, by omega⟩) ⁻¹' A i)
      = ⋂ i : Fin k, OAI.Rokhlin.timeMap T (OAI.Rokhlin.layoutTime (gapsOf t) i : ℤ) ⁻¹' A i := by
    refine Set.iInter_congr fun i => ?_
    rw [layout_gapsOf t ht1 i]
  rw [hset]
  refine hN (gapsOf t) fun i => ?_
  have h1 : i.val + 1 < k := by have := i.2; omega
  have h0 : i.val < k := by have := i.2; omega
  have hg := ht ⟨i.val, h0⟩ ⟨i.val + 1, h1⟩ rfl
  simp only [gapsOf, Nat.toPNat'_coe]
  rw [if_pos (by omega)]
  omega

theorem mix2 {μ : Measure Ω} {T : Ω ≃ᵐ Ω} (hmix : OAI.Rokhlin.IsMixing μ T) :
    OAI.Rokhlin.MixingOfOrder μ T 2 := by
  intro A hA
  have hg : Tendsto (fun g : Fin 1 → ℕ+ => ((g 0 : ℕ) : ℤ)) atTop (comap Int.natAbs atTop) := by
    rw [tendsto_comap_iff, tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (fun _ : Fin 1 => Nat.toPNat' b)] with g hg
    have := hg 0
    rw [← PNat.coe_le_coe, Nat.toPNat'_coe] at this
    simp only [Function.comp, Int.natAbs_natCast]
    split_ifs at this <;> omega
  have h := (hmix (A 0) (A 1) (hA 0) (hA 1)).comp hg
  rw [Fin.prod_univ_two]
  refine h.congr fun g => ?_
  simp only [Function.comp]
  congr 1
  ext x
  simp [Set.mem_iInter, Fin.forall_fin_two, OAI.Rokhlin.layoutTime, OAI.Rokhlin.timeMap]

theorem mixAll (H : type_of% @OAI.Rokhlin.mixing_all_finite_orders.{u}) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    (hmix : OAI.Rokhlin.IsMixing μ T) : ∀ k, 2 ≤ k → OAI.Rokhlin.MixingOfOrder μ T k := by
  intro k hk
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
  · exact mix2 hmix
  · exact H μ T hT hmix k hk3

theorem ball_mem {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} (A : Fin k → Set Ω) {ε : ℝ}
    (hε : 0 < ε) :
    (fun x : ℝ≥0∞ => x.toReal) ⁻¹' Metric.ball (∏ j, (μ (A j)).toReal) ε ∈ 𝓝 (∏ j, μ (A j)) := by
  rw [← ENNReal.toReal_prod]
  exact (ENNReal.tendsto_toReal (ENNReal.prod_ne_top fun j _ => measure_ne_top μ (A j)))
    (Metric.ball_mem_nhds _ hε)

theorem mixB {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω ≃ᵐ Ω}
    (hmix : ReaderB.IsMixing T μ) : OAI.Rokhlin.IsMixing μ T := by
  intro A B hA hB
  have h := hmix A B hA hB
  rw [← ENNReal.toReal_mul] at h
  exact ((ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B))).1 h).mono_left natAbs_le_cofinite

end core

/-! ## The closures -/

theorem A_every (H : type_of% @OAI.Rokhlin.mixing_all_finite_orders.{u}) :
    type_of% @ReaderA.reading_thm_1_1_every_order.{u} := by
  intro Ω _ μ _ T hT hmix k hk A hA
  have hmix' : OAI.Rokhlin.IsMixing μ T := fun A B hA hB =>
    (hmix A B hA hB).mono_left abs_le_natAbs
  have hk' := mixAll H hT hmix' k hk
  rw [tendsto_def]
  intro U hU
  obtain ⟨N, hN⟩ := free_form hT hk' (by omega) A hA hU
  exact mem_iInf_of_mem N (mem_principal.2 fun t ht => hN t ht.2)

theorem B_explicit (H : type_of% @OAI.Rokhlin.mixing_all_finite_orders.{u}) :
    type_of% @ReaderB.reading_thm_1_1_explicit.{u} := by
  intro Ω _ μ _ T hT hmix k hk A hA ε hε
  have hk' := H μ T hT (mixB hmix) k hk
  obtain ⟨N, hN⟩ := uniform hk' A hA (ball_mem A hε)
  refine ⟨N, fun n hpos hn => ?_⟩
  have := hN (toGaps n) (fun i => by simp [toGaps, Nat.toPNat'_coe, hpos i, hn i])
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  have hset : (⋂ j : Fin k, ReaderB.tpow T ((∑ i : Fin (k - 1) with i.val < j.val, n i : ℕ) : ℤ) ⁻¹' A j)
      = ⋂ j : Fin k, OAI.Rokhlin.timeMap T (OAI.Rokhlin.layoutTime (toGaps n) j : ℤ) ⁻¹' A j := by
    refine Set.iInter_congr fun j => ?_
    rw [layout_toGaps n hpos j]
    rfl
  rw [hset]
  exact this

theorem B_every (H : type_of% @OAI.Rokhlin.mixing_all_finite_orders.{u}) :
    type_of% @ReaderB.reading_thm_1_1_mixing_of_every_order.{u} := by
  intro Ω _ μ _ T hT hmix k hk A hA ε hε
  have hk' := mixAll H hT (mixB hmix) k hk
  obtain ⟨N, hN⟩ := free_form hT hk' (by omega) A hA (ball_mem A hε)
  refine ⟨N, fun t _ ht => ?_⟩
  have := hN t (fun i j hij => ht i j hij.symm)
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at this
  exact this

theorem C_thm (H : type_of% @OAI.Rokhlin.mixing_all_finite_orders.{u}) :
    type_of% @ReaderC.reading_thm_1_1.{u} := by
  intro Ω _ μ _ T hT hTinv hmp hmix p A hA
  let T' : Ω ≃ᵐ Ω := ⟨T, hT, hTinv⟩
  have hmp' : MeasurePreserving T' μ μ := hmp
  have hmix' : OAI.Rokhlin.IsMixing μ T' := fun A B hA hB =>
    (hmix A B hA hB).mono_left natAbs_le_cofinite
  have hk' := H μ T' hmp' hmix' (p + 3) (by omega)
  have h2 := (hk' A hA).comp (toGaps_tendsto' (p + 2))
  refine h2.congr' ?_
  refine mem_iInf_of_mem 0 (mem_principal.2 ?_)
  intro n hn
  show μ _ = μ _
  congr 1
  refine Set.iInter_congr fun j => ?_
  show OAI.Rokhlin.timeMap T' _ ⁻¹' A j = _
  rw [layout_toGaps (k := p + 3) n (fun i => (hn i).1) j, ReaderC.shift, Nat.cast_sum]
  rfl

theorem C_every (H : type_of% @OAI.Rokhlin.mixing_all_finite_orders.{u}) :
    type_of% @ReaderC.reading_mixing_every_order.{u} := by
  intro Ω _ μ _ T hT hTinv hmp hmix p A hA
  let T' : Ω ≃ᵐ Ω := ⟨T, hT, hTinv⟩
  have hmp' : MeasurePreserving T' μ μ := hmp
  have hmix' : OAI.Rokhlin.IsMixing μ T' := fun A B hA hB =>
    (hmix A B hA hB).mono_left natAbs_le_cofinite
  have hk' := mixAll H hmp' hmix' (p + 2) (by omega)
  rw [tendsto_def]
  intro U hU
  obtain ⟨N, hN⟩ := free_form hmp' hk' (by omega) A hA hU
  refine mem_iInf_of_mem N (mem_principal.2 fun t ht => hN t fun i j hij => ?_)
  have hi : i.val < p + 1 := by have := j.2; omega
  have h := ht.2 ⟨i.val, hi⟩
  have e1 : (⟨i.val, hi⟩ : Fin (p + 1)).succ = j := Fin.ext (by simp [hij])
  have e2 : (⟨i.val, hi⟩ : Fin (p + 1)).castSucc = i := Fin.ext rfl
  rwa [e1, e2] at h

end TargetO.RokhlinBC

#print axioms TargetO.RokhlinBC.A_every
#print axioms TargetO.RokhlinBC.B_explicit
#print axioms TargetO.RokhlinBC.B_every
#print axioms TargetO.RokhlinBC.C_thm
#print axioms TargetO.RokhlinBC.C_every
