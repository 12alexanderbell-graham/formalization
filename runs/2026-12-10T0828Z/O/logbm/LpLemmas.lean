import Mathlib
import ComparatorChallenges.LogBrunnMinkowski
import Closure.LogBM

/-! # Target O, family O47 (logarithmic and `L_p` Brunn–Minkowski): helpers for Corollary 1.2 (run 2026-12-10T0828Z).

The symmetric `L_p` Brunn–Minkowski inequality from the frozen log-BM statement `OAI.LogBrunnMinkowski.main`
(taken as a hypothesis `type_of% @main`, never retyped), by the standard derivation with one simplification: the
bodies are not rescaled. With `a = |K|`, `b = |L|`, `A = a^{1/n}`, `B = b^{1/n}`, `c = (1-t)A^p + tB^p`,
`s = tB^p/c ∈ [0,1]`, weighted AM-GM gives, on the unit sphere (where `h_K, h_L > 0` by symmetry),
`((1-t)h_K^p + t h_L^p)^{1/p} ≥ λ h_K^{1-s} h_L^s` with `λ = c^{1/p}/(A^{1-s}B^s)`, so
`λ • logCombination K L s ⊆ 𝒲[f_p]` and `|𝒲[f_p]| ≥ λ^n |K|^{1-s}|L|^s = c^{n/p}` by `main` at weight `s`.
The Wulff body lies in the ball of radius `max(R_K, R_L)`, so its volume is finite and `toReal` is faithful.
Only `p > 0` is used (the corollary's `p < 1` is not needed). Reuses `bdd_image`, `support_le` of `Closure.LogBM`.
-/

namespace TargetO.LogBMLp

/-- The pointwise step: with `c = (1-t)A^p + tB^p` and `s = tB^p/c`, weighted AM-GM gives
`c^{1/p} (X/A)^{1-s} (Y/B)^s ≤ ((1-t)X^p + tY^p)^{1/p}`, written with `X^{1-s}Y^s` and the constant
`c^{1/p}/(A^{1-s}B^s)`. -/
theorem pointwise {A B X Y p t : ℝ} (hA : 0 < A) (hB : 0 < B) (hX : 0 < X) (hY : 0 < Y) (hp : 0 < p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {c s : ℝ} (hc : c = (1 - t) * A ^ p + t * B ^ p) (hs : s = t * B ^ p / c) :
    c ^ (1 / p) / (A ^ (1 - s) * B ^ s) * (X ^ (1 - s) * Y ^ s) ≤
      ((1 - t) * X ^ p + t * Y ^ p) ^ (1 / p) := by
  have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hA p
  have hBp : 0 < B ^ p := Real.rpow_pos_of_pos hB p
  have hcpos : 0 < c := by
    rw [hc]
    rcases lt_or_eq_of_le ht1 with h | h
    · have : 0 < (1 - t) * A ^ p := mul_pos (by linarith) hAp
      have : 0 ≤ t * B ^ p := mul_nonneg ht0 hBp.le
      linarith
    · subst h; simpa using hBp
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (mul_nonneg ht0 hBp.le) hcpos.le
  have h1s : 1 - s = (1 - t) * A ^ p / c := by
    rw [hs]; field_simp; rw [hc]; ring
  have hs1 : 0 ≤ 1 - s := by rw [h1s]; exact div_nonneg (mul_nonneg (by linarith) hAp.le) hcpos.le
  set x := X / A with hx
  set y := Y / B with hy
  have hx0 : 0 < x := div_pos hX hA
  have hy0 : 0 < y := div_pos hY hB
  have hXe : X = A * x := by rw [hx]; field_simp
  have hYe : Y = B * y := by rw [hy]; field_simp
  have hsum : (1 - t) * X ^ p + t * Y ^ p = c * ((1 - s) * x ^ p + s * y ^ p) := by
    rw [hXe, hYe, Real.mul_rpow hA.le hx0.le, Real.mul_rpow hB.le hy0.le, h1s, hs]
    field_simp
  set z := x ^ (1 - s) * y ^ s with hz
  have hz0 : 0 ≤ z := mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hy0.le _)
  have hamgm : (x ^ p) ^ (1 - s) * (y ^ p) ^ s ≤ (1 - s) * x ^ p + s * y ^ p :=
    Real.geom_mean_le_arith_mean2_weighted hs1 hs0 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hy0.le _) (by ring)
  have hzp : z ^ p = (x ^ p) ^ (1 - s) * (y ^ p) ^ s := by
    rw [hz, Real.mul_rpow (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hy0.le _),
      ← Real.rpow_mul hx0.le, ← Real.rpow_mul hy0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hy0.le,
      mul_comm (1 - s) p, mul_comm s p]
  have hle : c * z ^ p ≤ (1 - t) * X ^ p + t * Y ^ p := by
    rw [hsum, hzp]; exact mul_le_mul_of_nonneg_left hamgm hcpos.le
  have hmono := Real.rpow_le_rpow (mul_nonneg hcpos.le (Real.rpow_nonneg hz0 _)) hle
    (le_of_lt (one_div_pos.2 hp))
  have hlhs : (c * z ^ p) ^ (1 / p) = c ^ (1 / p) * z := by
    rw [Real.mul_rpow hcpos.le (Real.rpow_nonneg hz0 _), ← Real.rpow_mul hz0,
      mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [hlhs] at hmono
  refine le_of_eq_of_le ?_ hmono
  rw [hz, hx, hy, Real.div_rpow hX.le hA.le, Real.div_rpow hY.le hB.le]
  have : 0 < A ^ (1 - s) := Real.rpow_pos_of_pos hA _
  have : 0 < B ^ s := Real.rpow_pos_of_pos hB _
  field_simp

open OAI.LogBrunnMinkowski MeasureTheory Metric
open scoped InnerProductSpace Pointwise

variable {n : ℕ}

theorem exists_bound {K : Set (Space n)} (hK : IsCompact K) : ∃ R, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun x hx => (hR x hx).trans (le_max_left _ _)⟩

/-- The support function of an origin-symmetric convex body is positive on the unit sphere. -/
theorem support_pos {K : Set (Space n)} (hK : IsConvexBody K) (hs : OriginSymmetric K) {u : Space n}
    (hu : ‖u‖ = 1) : 0 < support K u := by
  obtain ⟨R, -, hR⟩ := exists_bound hK.1
  have hb := TargetO.LogBM.bdd_image hR u hu
  obtain ⟨x, hx⟩ := hK.2.2
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  have hε2 : ‖(ε / 2) • u‖ < ε := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have h1 : x + (ε / 2) • u ∈ K := hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hε2)
  have h2 : x - (ε / 2) • u ∈ K := hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hε2)
  have h2' : -(x - (ε / 2) • u) ∈ K := (hs _).1 h2
  have i1 : ⟪x + (ε / 2) • u, u⟫_ℝ ≤ support K u := le_csSup hb ⟨_, h1, rfl⟩
  have i2 : ⟪-(x - (ε / 2) • u), u⟫_ℝ ≤ support K u := le_csSup hb ⟨_, h2', rfl⟩
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [inner_add_left, real_inner_smul_left, huu] at i1
  rw [inner_neg_left, inner_sub_left, real_inner_smul_left, huu] at i2
  linarith

/-- A Wulff body of a function bounded by `R ≥ 0` on the sphere lies in the closed ball of radius `R`. -/
theorem wulff_subset_closedBall {f : Space n → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ u : Space n, ‖u‖ = 1 → f u ≤ R) : wulff f ⊆ closedBall 0 R := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; exact hR
  set u : Space n := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx0
  have hxu : ⟪x, u⟫_ℝ = ‖x‖ := by
    simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    field_simp
  have h := hx u hu
  rw [hxu] at h
  exact h.trans (hf u hu)

/-- Wulff bodies are monotone and homogeneous: `c • 𝒲[g] ⊆ 𝒲[f]` when `c g ≤ f` on the sphere. -/
theorem smul_wulff_subset {f g : Space n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : Space n, ‖u‖ = 1 → c * g u ≤ f u) : c • wulff g ⊆ wulff f := by
  rintro _ ⟨x, hx, rfl⟩
  intro u hu
  rw [real_inner_smul_left]
  exact (mul_le_mul_of_nonneg_left (hx u hu) hc).trans (h u hu)

theorem vol_pos {K : Set (Space n)} (hK : IsConvexBody K) : 0 < (volume K).toReal := by
  have h0 : volume K ≠ 0 := by
    have := (isOpen_interior.measure_pos volume hK.2.2).ne'
    exact fun h => this (measure_mono_null interior_subset h)
  exact ENNReal.toReal_pos h0 hK.1.measure_lt_top.ne

/-- The symmetric `L_p` Brunn–Minkowski inequality (any `p > 0`) from the frozen log-BM statement, in the frozen
vocabulary, with finiteness of the Wulff body's volume. -/
theorem lp_bm (H : type_of% @main) (n : ℕ) (hn : 1 ≤ n) (K L : Set (Space n))
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hsK : OriginSymmetric K) (hsL : OriginSymmetric L)
    (p : ℝ) (hp : 0 < p) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (wulff (fun u => ((1 - t) * support K u ^ p + t * support L u ^ p) ^ (1 / p))) ≠ ⊤ ∧
      (1 - t) * (volume K).toReal ^ (p / n) + t * (volume L).toReal ^ (p / n) ≤
        (volume (wulff (fun u => ((1 - t) * support K u ^ p + t * support L u ^ p) ^ (1 / p)))).toReal
          ^ (p / n) := by
  set W := wulff (fun u => ((1 - t) * support K u ^ p + t * support L u ^ p) ^ (1 / p)) with hW
  have hKne : K.Nonempty := hK.2.2.mono interior_subset
  have hLne : L.Nonempty := hL.2.2.mono interior_subset
  -- finiteness: `W` lies in a ball
  obtain ⟨R1, hR10, hR1⟩ := exists_bound hK.1
  obtain ⟨R2, hR20, hR2⟩ := exists_bound hL.1
  have hWfin : volume W ≠ ⊤ := by
    have hsub : W ⊆ closedBall 0 (max R1 R2) := by
      refine wulff_subset_closedBall (le_max_of_le_left hR10) (fun u hu => ?_)
      have hKu := support_pos hK hsK hu
      have hLu := support_pos hL hsL hu
      have hKR : support K u ≤ max R1 R2 :=
        (TargetO.LogBM.support_le hKne hR1 u hu).trans (le_max_left _ _)
      have hLR : support L u ≤ max R1 R2 :=
        (TargetO.LogBM.support_le hLne hR2 u hu).trans (le_max_right _ _)
      have hR0 : 0 < max R1 R2 := hKu.trans_le hKR
      have e1 : 0 ≤ (1 - t) * support K u ^ p := mul_nonneg (by linarith) (Real.rpow_nonneg hKu.le _)
      have e2 : 0 ≤ t * support L u ^ p := mul_nonneg ht0 (Real.rpow_nonneg hLu.le _)
      calc ((1 - t) * support K u ^ p + t * support L u ^ p) ^ (1 / p)
          ≤ ((1 - t) * (max R1 R2) ^ p + t * (max R1 R2) ^ p) ^ (1 / p) := by
            apply Real.rpow_le_rpow (add_nonneg e1 e2) _ (le_of_lt (one_div_pos.2 hp))
            exact add_le_add
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hKu.le hKR hp.le) (by linarith))
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLu.le hLR hp.le) ht0)
        _ = max R1 R2 := by
            rw [show (1 - t) * (max R1 R2) ^ p + t * (max R1 R2) ^ p = (max R1 R2) ^ p by ring,
              ← Real.rpow_mul hR0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    exact ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Space n))).ne (measure_mono hsub)
  refine ⟨hWfin, ?_⟩
  -- normalisation constants
  have ha : 0 < (volume K).toReal := vol_pos hK
  have hb : 0 < (volume L).toReal := vol_pos hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := (volume K).toReal with ha_def
  set b := (volume L).toReal with hb_def
  set A := a ^ (1 / (n : ℝ)) with hA_def
  set B := b ^ (1 / (n : ℝ)) with hB_def
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have hB : 0 < B := Real.rpow_pos_of_pos hb _
  have hAp : A ^ p = a ^ (p / n) := by rw [hA_def, ← Real.rpow_mul ha.le]; ring_nf
  have hBp : B ^ p = b ^ (p / n) := by rw [hB_def, ← Real.rpow_mul hb.le]; ring_nf
  have hApos : 0 < A ^ p := Real.rpow_pos_of_pos hA p
  have hBpos : 0 < B ^ p := Real.rpow_pos_of_pos hB p
  set c := (1 - t) * A ^ p + t * B ^ p with hc
  have hcpos : 0 < c := by
    rw [hc]
    rcases lt_or_eq_of_le ht1 with h | h
    · have : 0 < (1 - t) * A ^ p := mul_pos (by linarith) hApos
      have : 0 ≤ t * B ^ p := mul_nonneg ht0 hBpos.le
      linarith
    · subst h; simpa using hBpos
  set s := t * B ^ p / c with hs
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg ht0 hBpos.le) hcpos.le
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hcpos, hc]
    have : 0 ≤ (1 - t) * A ^ p := mul_nonneg (by linarith) hApos.le
    linarith
  set lam := c ^ (1 / p) / (A ^ (1 - s) * B ^ s) with hlam_def
  have hlam : 0 < lam := div_pos (Real.rpow_pos_of_pos hcpos _)
    (mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _))
  -- `lam • (log-combination of K, L with weight s) ⊆ W`
  have hsub : lam • logCombination K L s ⊆ W := by
    refine smul_wulff_subset hlam.le (fun u hu => ?_)
    exact pointwise hA hB (support_pos hK hsK hu) (support_pos hL hsL hu) hp ht0 ht1 hc hs
  have hm := H n hn K L hK hL hsK hsL s hs0 hs1
  have hvol : volume (lam • logCombination K L s) =
      ENNReal.ofReal (|lam ^ n|) * volume (logCombination K L s) := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin]
  have hge : ENNReal.ofReal (|lam ^ n|) * (volume K ^ (1 - s) * volume L ^ s) ≤ volume W :=
    le_trans (mul_le_mul_of_nonneg_left hm zero_le) (hvol ▸ measure_mono hsub)
  have hreal := ENNReal.toReal_mono hWfin hge
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  have hApow : (A ^ (1 - s)) ^ (n : ℝ) = a ^ (1 - s) := by
    rw [← Real.rpow_mul hA.le, hA_def, ← Real.rpow_mul ha.le]; congr 1; field_simp
  have hBpow : (B ^ s) ^ (n : ℝ) = b ^ s := by
    rw [← Real.rpow_mul hB.le, hB_def, ← Real.rpow_mul hb.le]; congr 1; field_simp
  have key : |lam ^ n| * (a ^ (1 - s) * b ^ s) = c ^ ((n : ℝ) / p) := by
    rw [abs_of_pos (pow_pos hlam n), ← Real.rpow_natCast, hlam_def,
      Real.div_rpow (Real.rpow_nonneg hcpos.le _)
        (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _)),
      Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _), hApow, hBpow,
      ← Real.rpow_mul hcpos.le]
    have : 0 < a ^ (1 - s) := Real.rpow_pos_of_pos ha _
    have : 0 < b ^ s := Real.rpow_pos_of_pos hb _
    field_simp
  rw [key] at hreal
  have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hcpos.le _) hreal (div_nonneg hp.le hn'.le)
  rw [← Real.rpow_mul hcpos.le, show (n : ℝ) / p * (p / n) = 1 by field_simp, Real.rpow_one, hc, hAp,
    hBp] at hfin
  exact hfin

end TargetO.LogBMLp
