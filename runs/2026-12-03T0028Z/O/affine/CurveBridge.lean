import Closure.Affine

/-!
# `ClosureAffine.CurveBridge`, proved (run 2026-12-03T0028Z, target O, family O121 `affine`)

Run 2026-12-02T2228Z closed readers A and B of O121 modulo the Prop `ClosureAffine.CurveBridge`
(a frozen-intrinsic Cauchy sequence `x_k → y ∉ Ω` is traced by a finite-length `C¹` curve on
`(0,1)` in `Ω` tending to `y`). This file proves it (`curveBridge`) and hence the four readings
with no hypothesis.

Construction.
* `ψ`: the `C¹` monotone step `3c² - 2c³` with `c = max 0 (min s 1)`; `ψ' = 6c(1-c)` vanishes off
  `(0,1)`; `ψ` is strictly increasing on `[0,1]` and maps `ℝ` into `[0,1]`.
* For a path `γ`, `C¹` on `[0,1]` (the frozen admissible paths), `piece γ = γ ∘ ψ` is `C¹` on `ℝ`,
  constant (`= γ 0`, `= γ 1`) off `(0,1)`, and its length on `[0,1]` is at most the frozen
  `graphPathLength u γ` (one-dimensional change of variables
  `lintegral_image_eq_lintegral_abs_deriv_mul`, with `ψ` injective on `[0,1]`).
* Subsequence `z k = x (φ k)` with `graphEDist (z k) (z (k+1)) < (1/2)^k`, paths `γ k` of frozen
  length `< (1/2)^k`; knots `knot k = 1 - (1/2)^k`, rates `rate k = 2^(k+1)`;
  `glue t = z 0 + ∑' k, (piece (γ k) (rate k * (t - knot k)) - z k)`. Left of `knot N` the series
  is the finite sum over `k < N` (so `glue` is `C¹` on `(0,1)`), and on
  `[knot m, knot (m+1)]` it telescopes to `piece (γ m) (rate m * (t - knot m))`, with derivative
  `rate m • deriv (piece (γ m)) (…)` (the other pieces are flat there).
* Length: `(0,1) ⊆ ⋃ [knot m, knot (m+1)]`, each piece contributes `≤ (1/2)^m` (affine change of
  variables, then the `ψ` one), total `≤ 2`.
* Limit: on `[knot m, knot (m+1)]`, `‖glue t - z m‖ ≤ ` length of `piece (γ m)` `< (1/2)^m` (FTC).
-/

namespace ClosureAffineCurve

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-! ## The step `ψ` -/

/-- Clamp to `[0,1]`. -/
noncomputable def clamp (s : ℝ) : ℝ := max 0 (min s 1)

/-- The `C¹` step `3c² - 2c³`, `c = clamp s`. -/
noncomputable def ψ (s : ℝ) : ℝ := 3 * clamp s ^ 2 - 2 * clamp s ^ 3

/-- Its derivative. -/
noncomputable def ψ' (s : ℝ) : ℝ := 6 * clamp s * (1 - clamp s)

lemma clamp_of_mem {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : clamp s = s := by
  rw [clamp, min_eq_left h.2, max_eq_right h.1]

lemma clamp_of_nonpos {s : ℝ} (h : s ≤ 0) : clamp s = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

lemma clamp_of_one_le {s : ℝ} (h : 1 ≤ s) : clamp s = 1 := by
  rw [clamp, min_eq_right h, max_eq_right zero_le_one]

lemma clamp_mem (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_id.min continuous_const)

lemma ψ_mem (s : ℝ) : ψ s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := clamp_mem s
  unfold ψ
  constructor
  · nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 3 - 2 * clamp s)]
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1))
      (by linarith : (0 : ℝ) ≤ 1 + 2 * clamp s)]

lemma ψ'_nonneg (s : ℝ) : 0 ≤ ψ' s := by
  obtain ⟨h0, h1⟩ := clamp_mem s
  exact mul_nonneg (mul_nonneg (by norm_num) h0) (sub_nonneg.2 h1)

lemma ψ_of_nonpos {s : ℝ} (h : s ≤ 0) : ψ s = 0 := by
  simp [ψ, clamp_of_nonpos h]

lemma ψ_of_one_le {s : ℝ} (h : 1 ≤ s) : ψ s = 1 := by
  rw [ψ, clamp_of_one_le h]; norm_num

lemma ψ'_of_nonpos {s : ℝ} (h : s ≤ 0) : ψ' s = 0 := by
  simp [ψ', clamp_of_nonpos h]

lemma ψ'_of_one_le {s : ℝ} (h : 1 ≤ s) : ψ' s = 0 := by
  simp [ψ', clamp_of_one_le h]

lemma hasDerivAt_poly (x : ℝ) :
    HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3) (6 * x * (1 - x)) x := by
  have := ((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)
  convert this using 1
  norm_num
  ring

lemma hasDerivAt_ψ (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' x) (Icc 0 1) x := by
    intro x hx
    rw [show ψ' x = 6 * x * (1 - x) by rw [ψ', clamp_of_mem hx]]
    exact (hasDerivAt_poly x).hasDerivWithinAt.congr
      (fun y hy => by simp only [ψ, clamp_of_mem hy]) (by simp only [ψ, clamp_of_mem hx])
  have hL : ∀ x : ℝ, x ≤ 0 → HasDerivWithinAt ψ (ψ' x) (Iic 0) x := by
    intro x hx
    rw [ψ'_of_nonpos hx]
    exact (hasDerivWithinAt_const x (Iic (0 : ℝ)) (0 : ℝ)).congr (fun y hy => ψ_of_nonpos hy)
      (ψ_of_nonpos hx)
  have hR : ∀ x : ℝ, 1 ≤ x → HasDerivWithinAt ψ (ψ' x) (Ici 1) x := by
    intro x hx
    rw [ψ'_of_one_le hx]
    exact (hasDerivWithinAt_const x (Ici (1 : ℝ)) (1 : ℝ)).congr (fun y hy => ψ_of_one_le hy)
      (ψ_of_one_le hx)
  rcases lt_or_ge s 0 with h | h
  · exact (hL s h.le).hasDerivAt (Iic_mem_nhds h)
  rcases lt_or_ge s 1 with h' | h'
  · rcases eq_or_lt_of_le h with h0 | h0
    · subst h0
      refine ((hL 0 le_rfl).union (hI 0 ⟨le_rfl, zero_le_one⟩)).hasDerivAt
        (mem_of_superset (Iio_mem_nhds one_pos) fun y hy => ?_)
      rcases le_or_gt y 0 with hy0 | hy0
      · exact Or.inl hy0
      · exact Or.inr ⟨hy0.le, le_of_lt hy⟩
    · exact (hI s ⟨h, h'.le⟩).hasDerivAt (Icc_mem_nhds h0 h')
  · rcases eq_or_lt_of_le h' with h1 | h1
    · subst h1
      refine ((hI 1 ⟨zero_le_one, le_rfl⟩).union (hR 1 le_rfl)).hasDerivAt
        (mem_of_superset (Ioi_mem_nhds zero_lt_one) fun y hy => ?_)
      rcases le_or_gt y 1 with hy1 | hy1
      · exact Or.inl ⟨le_of_lt hy, hy1⟩
      · exact Or.inr hy1.le
    · exact (hR s h').hasDerivAt (mem_of_superset (Ioi_mem_nhds h1) Ioi_subset_Ici_self)

lemma deriv_ψ : deriv ψ = ψ' := funext fun s => (hasDerivAt_ψ s).deriv

lemma contDiff_ψ : ContDiff ℝ 1 ψ := by
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_ψ s).differentiableAt, ?_⟩
  rw [deriv_ψ]
  exact (continuous_const.mul continuous_clamp).mul (continuous_const.sub continuous_clamp)

lemma ψ_strictMonoOn : StrictMonoOn ψ (Icc 0 1) := by
  intro a ha b hb hab
  rw [ψ, ψ, clamp_of_mem ha, clamp_of_mem hb]
  have key : 0 < 3 * (a + b) - 2 * (a ^ 2 + a * b + b ^ 2) := by
    nlinarith [mul_nonneg ha.1 (sub_nonneg.2 ha.2), mul_nonneg hb.1 (sub_nonneg.2 hb.2),
      mul_nonneg ha.1 (sub_nonneg.2 hb.2),
      mul_pos (lt_of_le_of_lt ha.1 hab) (sub_pos.2 (lt_of_lt_of_le hab hb.2))]
  nlinarith [mul_pos (sub_pos.2 hab) key]

/-! ## Change of variables and speed -/

lemma cov_le {s t : Set ℝ} (hs : MeasurableSet s) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hinj : InjOn f s) (hmap : MapsTo f s t)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in s, ENNReal.ofReal |f' x| * g (f x) ≤ ∫⁻ x in t, g x := by
  rw [← lintegral_image_eq_lintegral_abs_deriv_mul hs hf hinj g]
  exact lintegral_mono_set hmap.image_subset

lemma sqrt_smul {n : ℕ} (L : OAI.AffineBernstein.Space n →L[ℝ] ℝ)
    (v : OAI.AffineBernstein.Space n) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (‖c • v‖ ^ 2 + (L (c • v)) ^ 2) = c * Real.sqrt (‖v‖ ^ 2 + (L v) ^ 2) := by
  rw [norm_smul, map_smul, smul_eq_mul, Real.norm_of_nonneg hc, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- FTC: the Euclidean displacement of a `C¹` curve on `[0,s] ⊆ [0,1]` is at most its graph length
on `[0,1]`. -/
lemma norm_sub_le_lintegral {n : ℕ} (u : OAI.AffineBernstein.Space n → ℝ)
    {η : ℝ → OAI.AffineBernstein.Space n} (hη : ContDiff ℝ 1 η) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal ‖η s - η 0‖ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (ReaderA.gSpeed u η t) := by
  have hd : ∀ x, HasDerivAt η (deriv η x) x := fun x =>
    ((hη.differentiable (by simp)) x).hasDerivAt
  have hc : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hint : IntervalIntegrable (deriv η) volume 0 s := hc.intervalIntegrable 0 s
  have hftc : ∫ t in (0 : ℝ)..s, deriv η t = η s - η 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hint
  have h1 : ‖η s - η 0‖ ≤ ∫ t in (0 : ℝ)..s, ‖deriv η t‖ :=
    hftc ▸ intervalIntegral.norm_integral_le_integral_norm hs.1
  rw [intervalIntegral.integral_of_le hs.1] at h1
  calc ENNReal.ofReal ‖η s - η 0‖ ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) s, ‖deriv η t‖) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ t in Ioc (0 : ℝ) s, ENNReal.ofReal ‖deriv η t‖ :=
        ofReal_integral_eq_lintegral_ofReal hint.1.norm (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) s, ENNReal.ofReal (ReaderA.gSpeed u η t) :=
        lintegral_mono fun t => ENNReal.ofReal_le_ofReal
          ((Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _)))
    _ ≤ _ := lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2))

/-! ## One piece: `γ ∘ ψ` -/

section Piece

variable {n : ℕ}

/-- The path `γ` (admissible for the frozen distance: `C¹` on `[0,1]`) run through the step `ψ`. -/
noncomputable def piece (γ : ℝ → OAI.AffineBernstein.Space n) (s : ℝ) : OAI.AffineBernstein.Space n :=
  γ (ψ s)

lemma hasDerivAt_piece {γ : ℝ → OAI.AffineBernstein.Space n} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (s : ℝ) : HasDerivAt (piece γ) (ψ' s • derivWithin γ (Icc 0 1) (ψ s)) s := by
  have hd : HasDerivWithinAt γ (derivWithin γ (Icc 0 1) (ψ s)) (Icc 0 1) (ψ s) :=
    (hγ.differentiableOn (by simp) _ (ψ_mem s)).hasDerivWithinAt
  exact hd.scomp_hasDerivAt s (hasDerivAt_ψ s) ψ_mem

lemma contDiff_piece {γ : ℝ → OAI.AffineBernstein.Space n} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    ContDiff ℝ 1 (piece γ) :=
  contDiffOn_univ.1 (hγ.comp contDiff_ψ.contDiffOn fun s _ => ψ_mem s)

lemma deriv_piece_of_nonpos {γ : ℝ → OAI.AffineBernstein.Space n}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) {s : ℝ} (hs : s ≤ 0) : deriv (piece γ) s = 0 := by
  rw [(hasDerivAt_piece hγ s).deriv, ψ'_of_nonpos hs, zero_smul]

lemma deriv_piece_of_one_le {γ : ℝ → OAI.AffineBernstein.Space n}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) {s : ℝ} (hs : 1 ≤ s) : deriv (piece γ) s = 0 := by
  rw [(hasDerivAt_piece hγ s).deriv, ψ'_of_one_le hs, zero_smul]

/-- The graph length of `γ ∘ ψ` on `[0,1]` is at most the frozen length of `γ`. -/
lemma length_piece_le (u : OAI.AffineBernstein.Space n → ℝ) {γ : ℝ → OAI.AffineBernstein.Space n}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (ReaderA.gSpeed u (piece γ) s) ≤
      OAI.AffineBernstein.graphPathLength u γ := by
  set G : ℝ → ℝ := fun r => Real.sqrt (‖derivWithin γ (Icc (0 : ℝ) 1) r‖ ^ 2 +
      (fderiv ℝ u (γ r) (derivWithin γ (Icc (0 : ℝ) 1) r)) ^ 2) with hG
  have hsp : ∀ s, ReaderA.gSpeed u (piece γ) s = ψ' s * G (ψ s) := by
    intro s
    unfold ReaderA.gSpeed
    rw [(hasDerivAt_piece hγ s).deriv]
    exact sqrt_smul _ _ (ψ'_nonneg s)
  calc ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (ReaderA.gSpeed u (piece γ) s)
        = ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |ψ' s| * ENNReal.ofReal (G (ψ s)) := by
          refine lintegral_congr fun s => ?_
          rw [hsp, abs_of_nonneg (ψ'_nonneg s), ENNReal.ofReal_mul (ψ'_nonneg s)]
    _ ≤ ∫⁻ r in Icc (0 : ℝ) 1, ENNReal.ofReal (G r) :=
          cov_le measurableSet_Icc (fun x _ => (hasDerivAt_ψ x).hasDerivWithinAt)
            ψ_strictMonoOn.injOn (fun x _ => ψ_mem x) (fun r => ENNReal.ofReal (G r))
    _ = OAI.AffineBernstein.graphPathLength u γ := rfl

end Piece

/-! ## Knots and rates -/

/-- `knot k = 1 - (1/2)^k`. -/
noncomputable def knot (k : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ k

/-- `rate k = 2^(k+1)`, the reciprocal of the length of `[knot k, knot (k+1)]`. -/
noncomputable def rate (k : ℕ) : ℝ := 2 ^ (k + 1)

lemma knot_zero : knot 0 = 0 := by simp [knot]

lemma knot_lt_one (k : ℕ) : knot k < 1 := by
  have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
  unfold knot; linarith

lemma knot_strictMono : StrictMono knot := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k
  unfold knot; rw [pow_succ]; linarith

lemma knot_mono : Monotone knot := knot_strictMono.monotone

lemma knot_nonneg (k : ℕ) : 0 ≤ knot k := knot_zero ▸ knot_mono (Nat.zero_le k)

lemma rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

lemma rate_mul (k : ℕ) : rate k * (knot (k + 1) - knot k) = 1 := by
  have h : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  unfold rate knot
  rw [pow_succ (1 / 2 : ℝ) k, pow_succ (2 : ℝ) k]
  linear_combination h

lemma exists_knot_gt {t : ℝ} (ht : t < 1) : ∃ N, t < knot N := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.2 ht) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨N, by unfold knot; linarith⟩

lemma exists_knot {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ∃ m, t ∈ Ico (knot m) (knot (m + 1)) := by
  classical
  have hex := exists_knot_gt ht.2
  obtain ⟨N, hN, hmin⟩ : ∃ N, t < knot N ∧ ∀ m < N, ¬ t < knot m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  cases N with
  | zero => rw [knot_zero] at hN; linarith [ht.1]
  | succ m => exact ⟨m, not_lt.1 (hmin m (Nat.lt_succ_self m)), hN⟩

/-! ## The glued curve -/

section Glue

variable {n : ℕ} (z : ℕ → OAI.AffineBernstein.Space n) (γ : ℕ → ℝ → OAI.AffineBernstein.Space n)

/-- The `k`-th increment. -/
noncomputable def term (k : ℕ) (t : ℝ) : OAI.AffineBernstein.Space n :=
  piece (γ k) (rate k * (t - knot k)) - z k

/-- The glued curve. -/
noncomputable def glue (t : ℝ) : OAI.AffineBernstein.Space n := z 0 + ∑' k, term z γ k t

variable {z γ}

lemma term_eq_zero (h0 : ∀ k, γ k 0 = z k) {k : ℕ} {t : ℝ} (ht : t ≤ knot k) :
    term z γ k t = 0 := by
  have : rate k * (t - knot k) ≤ 0 := by nlinarith [rate_pos k]
  simp only [term, piece, ψ_of_nonpos this, h0, sub_self]

lemma term_eq_step (h1 : ∀ k, γ k 1 = z (k + 1)) {k : ℕ} {t : ℝ} (ht : knot (k + 1) ≤ t) :
    term z γ k t = z (k + 1) - z k := by
  have : 1 ≤ rate k * (t - knot k) := by
    nlinarith [rate_pos k, rate_mul k, mul_nonneg (rate_pos k).le (sub_nonneg.2 ht)]
  simp only [term, piece, ψ_of_one_le this, h1]

lemma glue_eq_sum (h0 : ∀ k, γ k 0 = z k) {N : ℕ} {t : ℝ} (ht : t ≤ knot N) :
    glue z γ t = z 0 + ∑ k ∈ Finset.range N, term z γ k t := by
  unfold glue
  rw [tsum_eq_sum (s := Finset.range N) fun k hk =>
    term_eq_zero h0 (ht.trans (knot_mono (by simpa using hk)))]

lemma glue_eq_piece (h0 : ∀ k, γ k 0 = z k) (h1 : ∀ k, γ k 1 = z (k + 1)) {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (knot m) (knot (m + 1))) :
    glue z γ t = piece (γ m) (rate m * (t - knot m)) := by
  rw [glue_eq_sum h0 ht.2, Finset.sum_range_succ]
  have : ∑ k ∈ Finset.range m, term z γ k t = ∑ k ∈ Finset.range m, (z (k + 1) - z k) :=
    Finset.sum_congr rfl fun k hk =>
      term_eq_step h1 (le_trans (knot_mono (Finset.mem_range.1 hk)) ht.1)
  rw [this, Finset.sum_range_sub (fun k => z k)]
  simp only [term]
  abel

lemma hasDerivAt_term (hC : ∀ k, ContDiffOn ℝ 1 (γ k) (Icc 0 1)) (k : ℕ) (t : ℝ) :
    HasDerivAt (term z γ k) (rate k • deriv (piece (γ k)) (rate k * (t - knot k))) t := by
  have ha : HasDerivAt (fun t => rate k * (t - knot k)) (rate k) t := by
    simpa using ((hasDerivAt_id t).sub_const (knot k)).const_mul (rate k)
  have hp : HasDerivAt (piece (γ k)) (deriv (piece (γ k)) (rate k * (t - knot k)))
      (rate k * (t - knot k)) :=
    ((contDiff_piece (hC k)).differentiable (by simp) _).hasDerivAt
  exact (hp.scomp t ha).sub_const (z k)

lemma deriv_glue (hC : ∀ k, ContDiffOn ℝ 1 (γ k) (Icc 0 1)) (h0 : ∀ k, γ k 0 = z k) {m : ℕ}
    {t : ℝ} (ht : t ∈ Icc (knot m) (knot (m + 1))) :
    deriv (glue z γ) t = rate m • deriv (piece (γ m)) (rate m * (t - knot m)) := by
  have hev : glue z γ =ᶠ[𝓝 t] fun t' => z 0 + ∑ k ∈ Finset.range (m + 2), term z γ k t' := by
    filter_upwards [Iio_mem_nhds (ht.2.trans_lt (knot_strictMono (Nat.lt_succ_self (m + 1))))]
      with t' ht' using glue_eq_sum h0 (le_of_lt ht')
  have hd : HasDerivAt (fun t' => z 0 + ∑ k ∈ Finset.range (m + 2), term z γ k t')
      (∑ k ∈ Finset.range (m + 2), rate k • deriv (piece (γ k)) (rate k * (t - knot k))) t :=
    (HasDerivAt.fun_sum fun k _ => hasDerivAt_term hC k t).const_add (z 0)
  rw [hev.deriv_eq, hd.deriv, Finset.sum_eq_single m]
  · intro k _ hkm
    rcases lt_or_gt_of_ne hkm with h | h
    · have hk : knot (k + 1) ≤ t := le_trans (knot_mono h) ht.1
      have : 1 ≤ rate k * (t - knot k) := by
        nlinarith [rate_pos k, rate_mul k, mul_nonneg (rate_pos k).le (sub_nonneg.2 hk)]
      rw [deriv_piece_of_one_le (hC k) this, smul_zero]
    · have hk : t ≤ knot k := le_trans ht.2 (knot_mono h)
      have : rate k * (t - knot k) ≤ 0 := by nlinarith [rate_pos k]
      rw [deriv_piece_of_nonpos (hC k) this, smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma gSpeed_glue (u : OAI.AffineBernstein.Space n → ℝ) (hC : ∀ k, ContDiffOn ℝ 1 (γ k) (Icc 0 1))
    (h0 : ∀ k, γ k 0 = z k) (h1 : ∀ k, γ k 1 = z (k + 1)) {m : ℕ} {t : ℝ}
    (ht : t ∈ Icc (knot m) (knot (m + 1))) :
    ReaderA.gSpeed u (glue z γ) t =
      rate m * ReaderA.gSpeed u (piece (γ m)) (rate m * (t - knot m)) := by
  unfold ReaderA.gSpeed
  rw [deriv_glue hC h0 ht, glue_eq_piece h0 h1 ht]
  exact sqrt_smul _ _ (rate_pos m).le

/-- The gluing lemma: consecutive frozen-admissible paths of lengths `< (1/2)^k` between the
points of a sequence converging to `y` give a curve as in `CurveBridge`. -/
theorem exists_curve {Ω : Set (OAI.AffineBernstein.Space n)} (u : OAI.AffineBernstein.Space n → ℝ)
    (hC : ∀ k, ContDiffOn ℝ 1 (γ k) (Icc 0 1)) (hM : ∀ k, MapsTo (γ k) (Icc 0 1) Ω)
    (h0 : ∀ k, γ k 0 = z k) (h1 : ∀ k, γ k 1 = z (k + 1))
    (hL : ∀ k, OAI.AffineBernstein.graphPathLength u (γ k) < ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
    {y : OAI.AffineBernstein.Space n} (hzy : Tendsto z atTop (𝓝 y)) :
    ∃ Γ : ℝ → OAI.AffineBernstein.Space n, ContDiffOn ℝ 1 Γ (Ioo 0 1) ∧ MapsTo Γ (Ioo 0 1) Ω ∧
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (ReaderA.gSpeed u Γ t)) < ⊤ ∧
      Tendsto Γ (𝓝[<] 1) (𝓝 y) := by
  have harg : ∀ m {t : ℝ}, t ∈ Icc (knot m) (knot (m + 1)) →
      rate m * (t - knot m) ∈ Icc (0 : ℝ) 1 := by
    intro m t ht
    constructor
    · nlinarith [rate_pos m, ht.1]
    · nlinarith [rate_pos m, rate_mul m, mul_nonneg (rate_pos m).le (sub_nonneg.2 ht.2)]
  refine ⟨glue z γ, ?_, ?_, ?_, ?_⟩
  · -- `C¹` on `(0,1)`: locally a finite sum
    intro t ht
    obtain ⟨N, hN⟩ := exists_knot_gt ht.2
    have hev : glue z γ =ᶠ[𝓝 t] fun t' => z 0 + ∑ k ∈ Finset.range N, term z γ k t' := by
      filter_upwards [Iio_mem_nhds hN] with t' ht' using glue_eq_sum h0 (le_of_lt ht')
    have hcd : ContDiff ℝ 1 (fun t' => z 0 + ∑ k ∈ Finset.range N, term z γ k t') :=
      contDiff_const.add (ContDiff.sum fun k _ =>
        ((contDiff_piece (hC k)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
          contDiff_const)
    exact (hcd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · -- stays in `Ω`
    intro t ht
    obtain ⟨m, hm⟩ := exists_knot ⟨ht.1.le, ht.2⟩
    rw [glue_eq_piece h0 h1 ⟨hm.1, hm.2.le⟩]
    exact hM m (ψ_mem _)
  · -- finite length
    have hcover : Ioo (0 : ℝ) 1 ⊆ ⋃ m, Icc (knot m) (knot (m + 1)) := fun t ht => by
      obtain ⟨m, hm⟩ := exists_knot ⟨ht.1.le, ht.2⟩
      exact mem_iUnion.2 ⟨m, hm.1, hm.2.le⟩
    have hpiece : ∀ m, ∫⁻ t in Icc (knot m) (knot (m + 1)),
        ENNReal.ofReal (ReaderA.gSpeed u (glue z γ) t) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
      intro m
      have ha : ∀ t, HasDerivAt (fun t => rate m * (t - knot m)) (rate m) t := fun t => by
        simpa using ((hasDerivAt_id t).sub_const (knot m)).const_mul (rate m)
      calc ∫⁻ t in Icc (knot m) (knot (m + 1)), ENNReal.ofReal (ReaderA.gSpeed u (glue z γ) t)
          ≤ ∫⁻ t in Icc (knot m) (knot (m + 1)), ENNReal.ofReal |rate m| *
              ENNReal.ofReal (ReaderA.gSpeed u (piece (γ m)) (rate m * (t - knot m))) :=
            setLIntegral_mono' measurableSet_Icc fun t ht => le_of_eq (by
              rw [gSpeed_glue u hC h0 h1 ht, abs_of_pos (rate_pos m),
                ENNReal.ofReal_mul (rate_pos m).le])
        _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (ReaderA.gSpeed u (piece (γ m)) s) :=
            cov_le (f := fun t => rate m * (t - knot m)) measurableSet_Icc
              (fun t _ => (ha t).hasDerivWithinAt)
              (fun x _ y _ hxy => by
                have := (mul_right_inj' (rate_pos m).ne').1 hxy
                linarith)
              (fun t ht => harg m ht) (fun s => ENNReal.ofReal (ReaderA.gSpeed u (piece (γ m)) s))
        _ ≤ OAI.AffineBernstein.graphPathLength u (γ m) := length_piece_le u (hC m)
        _ ≤ _ := (hL m).le
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (ReaderA.gSpeed u (glue z γ) t)
        ≤ ∫⁻ t in ⋃ m, Icc (knot m) (knot (m + 1)),
            ENNReal.ofReal (ReaderA.gSpeed u (glue z γ) t) := lintegral_mono_set hcover
      _ ≤ ∑' m, ∫⁻ t in Icc (knot m) (knot (m + 1)),
            ENNReal.ofReal (ReaderA.gSpeed u (glue z γ) t) := lintegral_iUnion_le _ _
      _ ≤ ∑' m, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := ENNReal.tsum_le_tsum hpiece
      _ = ENNReal.ofReal (∑' m, (1 / 2 : ℝ) ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_geometric_two).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  · -- tends to `y`
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨M, hM'⟩ := Metric.tendsto_atTop.1 hzy _ (half_pos hε)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨1 - knot (max M K), by linarith [knot_lt_one (max M K)], fun t ht hdist => ?_⟩
    have ht1 : t < 1 := ht
    have htM : knot (max M K) < t := by
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith
    obtain ⟨m, hm⟩ := exists_knot ⟨(knot_nonneg _).trans htM.le, ht1⟩
    have hmM : max M K ≤ m := by
      by_contra h
      have := knot_mono (Nat.succ_le_of_lt (not_le.1 h))
      linarith [hm.2]
    rw [glue_eq_piece h0 h1 ⟨hm.1, hm.2.le⟩]
    have hp0 : piece (γ m) 0 = z m := by simp only [piece, ψ_of_nonpos le_rfl, h0]
    have hlen : ‖piece (γ m) (rate m * (t - knot m)) - z m‖ < (1 / 2 : ℝ) ^ m := by
      have h := (norm_sub_le_lintegral u (contDiff_piece (hC m))
        (harg m ⟨hm.1, hm.2.le⟩)).trans_lt ((length_piece_le u (hC m)).trans_lt (hL m))
      rw [hp0] at h
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hmM)
    have hzm := hM' m (le_trans (le_max_left _ _) hmM)
    calc dist (piece (γ m) (rate m * (t - knot m))) y
        ≤ dist (piece (γ m) (rate m * (t - knot m))) (z m) + dist (z m) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_eq_norm]
          exact add_lt_add (hlen.trans_le (hpow.trans hK.le)) hzm
      _ = ε := add_halves ε

end Glue

/-! ## The bridge -/

/-- **`CurveBridge`, proved.** -/
theorem curveBridge : ClosureAffine.CurveBridge := by
  intro n Ω u _ _ _ x _ hcau y _ hxy
  choose N hN using fun k : ℕ => hcau ((1 / 2 : ℝ) ^ k) (by positivity)
  set φ : ℕ → ℕ := fun k => k + ∑ j ∈ Finset.range (k + 1), N j with hφdef
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    simp only [hφdef, Finset.sum_range_succ]; omega
  have hφN : ∀ k, N k ≤ φ k := fun k => by
    have := Finset.single_le_sum (f := N) (fun j _ => Nat.zero_le (N j)) (Finset.self_mem_range_succ k)
    simp only [hφdef]; omega
  set z : ℕ → OAI.AffineBernstein.Space n := fun k => x (φ k) with hzdef
  have hz : ∀ k, OAI.AffineBernstein.graphEDist Ω u (z k) (z (k + 1)) <
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k =>
    hN k (φ k) (hφN k) (φ (k + 1)) ((hφN k).trans (hφ.monotone (Nat.le_succ k)))
  have hpath : ∀ k, ∃ g : ℝ → OAI.AffineBernstein.Space n, ContDiffOn ℝ 1 g (Icc 0 1) ∧
      MapsTo g (Icc 0 1) Ω ∧ g 0 = z k ∧ g 1 = z (k + 1) ∧
      OAI.AffineBernstein.graphPathLength u g < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    have h := hz k
    unfold OAI.AffineBernstein.graphEDist at h
    simp only [iInf_lt_iff] at h
    obtain ⟨g, a, b, c, d, e⟩ := h
    exact ⟨g, a, b, c, d, e⟩
  choose γ hC hM h0 h1 hL using hpath
  exact exists_curve u hC hM h0 h1 hL (hxy.comp hφ.tendsto_atTop)

/-! ## The four readings of readers A and B, with no hypothesis -/

theorem affine_A_readingMain : type_of% @ReaderA.readingMain :=
  ClosureAffine.closure_A_readingMain_of_bridge curveBridge

theorem affine_A_readingInParticular : type_of% @ReaderA.readingInParticular :=
  ClosureAffine.closure_A_readingInParticular_of_bridge curveBridge

theorem affine_B_readingMain : type_of% @ReaderB.readingMain :=
  ClosureAffine.closure_B_readingMain_of_bridge curveBridge

theorem affine_B_readingInParticular : type_of% @ReaderB.readingInParticular :=
  ClosureAffine.closure_B_readingInParticular_of_bridge curveBridge

end ClosureAffineCurve

#print axioms ClosureAffineCurve.curveBridge
#print axioms ClosureAffineCurve.exists_curve
#print axioms ClosureAffineCurve.affine_A_readingMain
#print axioms ClosureAffineCurve.affine_A_readingInParticular
#print axioms ClosureAffineCurve.affine_B_readingMain
#print axioms ClosureAffineCurve.affine_B_readingInParticular
