-- Copy of runs/2026-12-04T2028Z/O/threestateC/Assemble.lean (run 2026-12-18T0827Z): imports retargeted from the comparator challenge (and its closure modules) to OpenAI's library module OAI.Probability.ThreeState.Main; otherwise verbatim.
import Closure.ThreeStateLiftL

/-!
# Reader C's advantage equals reader B's: assembly (O152 `threestate`, run 2026-12-04T2028Z)

`advC_eq_advB`: `ReaderC.advantage ℓ off lam = ReaderB.advE off lam ℓ` for every nonnegative offspring
weight `off` and admissible `λ`. Reader C's sums over labelled sets are moved to full labelled trees by
`enc` (`tsum_enc_finset`), its posterior is reader B's (`postC_enc`), and the advantage is regrouped by
observation (`Equiv.sigmaFiberEquiv`, `ENNReal.tsum_sigma'`).
-/

open scoped ENNReal
open Finset

namespace ThreeStateC

/-- Full labelled trees whose set satisfies `P` are reader C's labelled sets satisfying `P`. -/
noncomputable def eSub (ℓ : ℕ) (P : Finset (List ℕ × Fin 3) → Prop) :
    {u : LT ℓ // P (enc ℓ u)} ≃ {T : Finset (List ℕ × Fin 3) // ReaderC.IsLabelled ℓ T ∧ P T} :=
  Equiv.ofBijective (fun u => ⟨enc ℓ u.1, enc_labelled ℓ u.1, u.2⟩) ⟨
    fun u v h => Subtype.ext (enc_injective ℓ (congrArg Subtype.val h)),
    fun T => by
      obtain ⟨t, ht⟩ := enc_surjective ℓ T.1 T.2.1
      exact ⟨⟨t, by rw [ht]; exact T.2.2⟩, Subtype.ext ht⟩⟩

/-- Full labelled trees are reader C's labelled sets. -/
noncomputable def eAll (ℓ : ℕ) : LT ℓ ≃ {T : Finset (List ℕ × Fin 3) // ReaderC.IsLabelled ℓ T} :=
  Equiv.ofBijective (fun u => ⟨enc ℓ u, enc_labelled ℓ u⟩) ⟨
    fun u v h => enc_injective ℓ (congrArg Subtype.val h),
    fun T => by
      obtain ⟨t, ht⟩ := enc_surjective ℓ T.1 T.2
      exact ⟨t, Subtype.ext ht⟩⟩

theorem tsum_enc_finset (ℓ : ℕ) (P : Finset (List ℕ × Fin 3) → Prop) (S : Finset (LT ℓ))
    (hS : ∀ u, P (enc ℓ u) ↔ u ∈ S) (F : Finset (List ℕ × Fin 3) → ℝ≥0∞) :
    ∑' T : {T : Finset (List ℕ × Fin 3) // ReaderC.IsLabelled ℓ T ∧ P T}, F T.1 =
      ∑ u ∈ S, F (enc ℓ u) := by
  rw [← (eSub ℓ P).tsum_eq (fun T => F T.1)]
  exact ((Equiv.subtypeEquivRight hS).tsum_eq (fun v => F (enc ℓ v.1))).trans
    (Finset.tsum_subtype S (fun u => F (enc ℓ u)))

/-! ## Reader B's joint and marginal masses as sums over lifts -/

theorem joint_eq (off : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : ReaderB.Obs ℓ) (s : Fin 3) :
    ReaderB.joint off lam ℓ o s =
      ∑ u ∈ (lifts ℓ o).filter (fun u => root ℓ u = s), (1 / 3) * wt off lam ℓ u := by
  rw [ReaderB.joint, lik_eq, mul_sum]

theorem marg_eq (off : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : ReaderB.Obs ℓ) :
    ReaderB.marg off lam ℓ o = ∑ u ∈ lifts ℓ o, (1 / 3) * wt off lam ℓ u := by
  rw [ReaderB.marg]
  simp_rw [joint_eq]
  exact sum_fiberwise (lifts ℓ o) (root ℓ) _

theorem ofReal_sum_weight (off : ℕ → ℝ) (hoff : ∀ n, 0 ≤ off n) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) (ℓ : ℕ) (S : Finset (LT ℓ)) :
    ∑ u ∈ S, ENNReal.ofReal (ReaderC.weight ℓ off lam (enc ℓ u)) =
      ENNReal.ofReal (∑ u ∈ S, (1 / 3) * wt off lam ℓ u) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun u _ =>
    mul_nonneg (by norm_num) (wt_nonneg off hoff lam h1 h2 ℓ u)]
  exact sum_congr rfl fun u _ => by rw [enc_weight]

/-! ## Reader C's posterior is reader B's -/

theorem postC_enc (off : ℕ → ℝ) (hoff : ∀ n, 0 ≤ off n) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) (ℓ : ℕ) (t : LT ℓ) (s : Fin 3) :
    ReaderC.post ℓ off lam (enc ℓ t) s = ReaderB.post off lam ℓ (fg ℓ t) s := by
  have hD : (∑' T' : {T' // ReaderC.IsLabelled ℓ T' ∧
      ReaderC.obs ℓ T' = ReaderC.obs ℓ (enc ℓ t)}, ENNReal.ofReal (ReaderC.weight ℓ off lam T'.1)) =
      ENNReal.ofReal (ReaderB.marg off lam ℓ (fg ℓ t)) := by
    rw [tsum_enc_finset ℓ (fun T' => ReaderC.obs ℓ T' = ReaderC.obs ℓ (enc ℓ t)) (lifts ℓ (fg ℓ t))
      (fun u => by rw [enc_obs, mem_lifts]) (fun T => ENNReal.ofReal (ReaderC.weight ℓ off lam T)),
      ofReal_sum_weight off hoff lam h1 h2, marg_eq]
  have hN : (∑' T' : {T' // ReaderC.IsLabelled ℓ T' ∧ ReaderC.obs ℓ T' = ReaderC.obs ℓ (enc ℓ t) ∧
      (([] : List ℕ), s) ∈ T'.val}, ENNReal.ofReal (ReaderC.weight ℓ off lam T'.1)) =
      ENNReal.ofReal (ReaderB.joint off lam ℓ (fg ℓ t) s) := by
    rw [tsum_enc_finset ℓ (fun T' => ReaderC.obs ℓ T' = ReaderC.obs ℓ (enc ℓ t) ∧
        (([] : List ℕ), s) ∈ T'.val) ((lifts ℓ (fg ℓ t)).filter (fun u => root ℓ u = s))
      (fun u => by rw [Finset.mem_val, enc_obs, enc_root, mem_filter, mem_lifts])
      (fun T => ENNReal.ofReal (ReaderC.weight ℓ off lam T)),
      ofReal_sum_weight off hoff lam h1 h2, joint_eq]
  have hm0 : 0 ≤ ReaderB.marg off lam ℓ (fg ℓ t) := by
    rw [marg_eq]
    exact sum_nonneg fun u _ => mul_nonneg (by norm_num) (wt_nonneg off hoff lam h1 h2 ℓ u)
  have hj0 : 0 ≤ ReaderB.joint off lam ℓ (fg ℓ t) s := by
    rw [joint_eq]
    exact sum_nonneg fun u _ => mul_nonneg (by norm_num) (wt_nonneg off hoff lam h1 h2 ℓ u)
  unfold ReaderC.post ReaderB.post
  rw [hD, hN]
  by_cases hm : ReaderB.marg off lam ℓ (fg ℓ t) = 0
  · rw [if_pos (by rw [hm, ENNReal.ofReal_zero]), if_pos hm]
  · have hpos : 0 < ReaderB.marg off lam ℓ (fg ℓ t) := lt_of_le_of_ne hm0 (Ne.symm hm)
    rw [if_neg (by rw [ENNReal.ofReal_eq_zero, not_le]; exact hpos), if_neg hm,
      ENNReal.toReal_div, ENNReal.toReal_ofReal hj0, ENNReal.toReal_ofReal hm0]

/-! ## The advantages -/

theorem advC_eq_advB (off : ℕ → ℝ) (hoff : ∀ n, 0 ≤ off n) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) (ℓ : ℕ) : ReaderC.advantage ℓ off lam = ReaderB.advE off lam ℓ := by
  set τ : ReaderB.Obs ℓ → ℝ := fun o => ReaderB.tv (ReaderB.post off lam ℓ o) (fun _ => 1 / 3)
    with hτ
  set G : LT ℓ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal ((1 / 3) * wt off lam ℓ t) * ENNReal.ofReal (τ (fg ℓ t)) with hG
  have h1' : ReaderC.advantage ℓ off lam = ∑' t, G t := by
    unfold ReaderC.advantage
    rw [← (eAll ℓ).tsum_eq]
    refine tsum_congr fun t => ?_
    change ENNReal.ofReal (ReaderC.weight ℓ off lam (enc ℓ t)) *
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ s : Fin 3, |ReaderC.post ℓ off lam (enc ℓ t) s - 1 / 3|) = _
    simp_rw [enc_weight, postC_enc off hoff lam h1 h2]
    rfl
  rw [h1', ← (Equiv.sigmaFiberEquiv (fg ℓ)).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun o => ?_
  have hm0 : 0 ≤ ReaderB.marg off lam ℓ o := by
    rw [marg_eq]
    exact sum_nonneg fun u _ => mul_nonneg (by norm_num) (wt_nonneg off hoff lam h1 h2 ℓ u)
  rw [← (Equiv.subtypeEquivRight (fun t => (mem_lifts ℓ o t).symm) :
    {t : LT ℓ // fg ℓ t = o} ≃ {t : LT ℓ // t ∈ lifts ℓ o}).symm.tsum_eq]
  change ∑' v : {t : LT ℓ // t ∈ lifts ℓ o}, G v.1 = _
  rw [Finset.tsum_subtype (lifts ℓ o) G, ENNReal.ofReal_mul hm0]
  have hfib : ∀ t ∈ lifts ℓ o, ENNReal.ofReal ((1 / 3) * wt off lam ℓ t) * ENNReal.ofReal (τ (fg ℓ t)) =
      ENNReal.ofReal ((1 / 3) * wt off lam ℓ t) * ENNReal.ofReal (τ o) := fun t ht => by
    rw [(mem_lifts ℓ o t).1 ht]
  rw [sum_congr rfl hfib, ← sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun u _ =>
      mul_nonneg (by norm_num) (wt_nonneg off hoff lam h1 h2 ℓ u), ← marg_eq]

#print axioms advC_eq_advB

end ThreeStateC
