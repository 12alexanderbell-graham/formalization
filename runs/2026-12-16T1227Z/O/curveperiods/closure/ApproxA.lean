import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodApproximation

/-!
Closures for reader A's claims `reading_irrationality_exponent`, `reading_polynomial_approximation`
and `reading_simultaneous_approximation` (run 2026-12-16T1227Z, curve periods) against OpenAI's frozen
statements `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`,
`.polynomial_approximation` and `.simultaneous_approximation`: frozen ⇒ reading.
-/

namespace TargetO.CurveApproxA

open Filter Polynomial Topology

/-! ## Reader A's field is contained in the frozen curve-period field -/

lemma iterRev_eq (X : ReaderCurveA.SmoothAffineCurve) (γ : ℝ → X.Point) :
    ∀ (v : List (X.A × X.A)) (s : ℝ), ReaderCurveA.iterRev X γ v s =
      OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral (fun s => (γ s : X.A → ℂ))
        (v.map (fun p => [p])) s
  | [], s => by
    simp [ReaderCurveA.iterRev, OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral]
  | (f, g) :: w, s => by
    simp only [ReaderCurveA.iterRev, List.map_cons,
      OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    congr 1
    funext t
    rw [iterRev_eq X γ w t]
    ring

theorem F_le : ReaderCurveA.F ≤ OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField := by
  unfold ReaderCurveA.F OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField
  rw [IntermediateField.adjoin_le_iff]
  rintro z ⟨X, γ, w, h0, h1, rfl⟩
  apply IntermediateField.subset_adjoin
  refine ⟨X.A, inferInstance, inferInstance, inferInstance, γ.γ, ?_, ?_, ?_, h0, h1,
    w.reverse.map (fun p => [p]), ?_⟩
  · funext P
    exact X.relDimOne P
  · intro f
    exact (γ.contDiff f).continuousOn
  · refine ⟨1, fun i => (i : ℝ), by simp, by simp, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨by simp, fun f => ?_⟩
    simpa using γ.contDiff f
  · exact iterRev_eq X γ.γ w.reverse 1

/-! ## Irrationality exponent -/

section Irr

variable {x : ℝ}

lemma irr_ne (hx : Irrational x) (q : ℚ) : x ≠ (q : ℝ) := fun h => hx ⟨q, h.symm⟩

/-- Only finitely many rationals with denominator `< N` lie within distance `1` of `x`. -/
lemma finite_den_lt (x : ℝ) (N : ℕ) : {r : ℚ | r.den < N ∧ |x - r| < 1}.Finite := by
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈(|x| + 1) * N⌉ := ⟨_, rfl⟩
  refine (((Set.finite_Icc (-K) K).prod (Set.finite_Iio N)).image
    (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)).subset ?_
  rintro r ⟨hden, hr⟩
  refine ⟨(r.num, r.den), ⟨?_, hden⟩, Rat.num_div_den r⟩
  have hr' : |(r : ℝ)| < |x| + 1 := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) x
    rw [abs_sub_comm] at this
    linarith
  have hd0 : (r.den : ℝ) ≠ 0 := (Nat.cast_pos.2 r.den_pos).ne'
  have hnum : |(r.num : ℝ)| = |(r : ℝ)| * r.den := by
    rw [Rat.cast_def (K := ℝ) r, abs_div, Nat.abs_cast, div_mul_cancel₀ _ hd0]
  have hKr : |(r.num : ℝ)| ≤ K := by
    calc |(r.num : ℝ)| = |(r : ℝ)| * r.den := hnum
      _ ≤ (|x| + 1) * N :=
          mul_le_mul hr'.le (by exact_mod_cast hden.le) (by positivity) (by positivity)
      _ ≤ K := by rw [hK]; exact Int.le_ceil _
  have : |r.num| ≤ K := by exact_mod_cast hKr
  exact abs_le.1 this

lemma P_of_nonpos (hx : Irrational x) {μ : ℝ} (hμ : μ ≤ 0) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < (n : ℝ) ^ (-μ) := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨⌊x * n⌋, ?_, ?_⟩
  · intro h
    exact hx ⟨(⌊x * n⌋ : ℚ) / n, by push_cast; exact h.symm⟩
  · have h1 := Int.floor_le (x * n)
    have h2 := Int.lt_floor_add_one (x * n)
    have h3 : 1 ≤ (n : ℝ) ^ (-μ) := Real.one_le_rpow hn' (by linarith)
    have h4 : (⌊x * n⌋ : ℝ) / n ≤ x := by rw [div_le_iff₀ hn0]; exact h1
    have h5 : x - 1 < (⌊x * n⌋ : ℝ) / n := by
      rw [lt_div_iff₀ hn0, sub_mul, one_mul]; linarith
    rw [abs_lt]
    constructor <;> linarith

lemma Q_of_nonpos (x : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    {r : ℚ | |x - r| < (r.den : ℝ) ^ (-μ)}.Infinite := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - 1 < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  have hab : a < b := by exact_mod_cast hb1
  refine (Set.Ioo_infinite hab).mono fun r hr => ?_
  have hr1 : (a : ℝ) < r := by exact_mod_cast hr.1
  have hr2 : (r : ℝ) < b := by exact_mod_cast hr.2
  have h3 : (1 : ℝ) ≤ (r.den : ℝ) ^ (-μ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 r.den_pos) (by linarith)
  show |x - r| < _
  rw [abs_lt]
  constructor <;> linarith

lemma P_of_Q (hx : Irrational x) {μ : ℝ} (hμ : 0 < μ)
    (hQ : {r : ℚ | |x - r| < (r.den : ℝ) ^ (-μ)}.Infinite) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < (n : ℝ) ^ (-μ) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨r, hrS, hrT⟩ := (hQ.sdiff (finite_den_lt x N)).nonempty
  have hrS' : |x - r| < (r.den : ℝ) ^ (-μ) := hrS
  have hle : (r.den : ℝ) ^ (-μ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 r.den_pos) (by linarith)
  have hN : N ≤ r.den := by
    by_contra hc
    exact hrT ⟨by omega, by linarith⟩
  refine ⟨r.den, hN, r.num, ?_, ?_⟩
  · rw [← Rat.cast_def]
    exact irr_ne hx r
  · rwa [← Rat.cast_def]

lemma Q_of_P (hx : Irrational x) {μ : ℝ} (hμ : 0 < μ)
    (hP : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < (n : ℝ) ^ (-μ)) :
    {r : ℚ | |x - r| < (r.den : ℝ) ^ (-μ)}.Infinite := by
  intro hS
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-μ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hμ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, ∀ r ∈ {r : ℚ | |x - r| < (r.den : ℝ) ^ (-μ)},
      (n : ℝ) ^ (-μ) < |x - r| := by
    refine hS.eventually_all.2 fun r _ => ?_
    exact hlim.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 (irr_ne hx r)))
  obtain ⟨n, ⟨m, -, hlt⟩, hall, hn1⟩ :=
    (hP.and_eventually (hev.and (eventually_ge_atTop 1))).exists
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = (m : ℚ) / ((n : ℤ) : ℚ) := ⟨_, rfl⟩
  have hrx : (r : ℝ) = m / n := by rw [hr]; simp
  have hden : (r.den : ℝ) ≤ n := by
    have h1 : (r.den : ℤ) ∣ (n : ℤ) := by
      rw [hr, Rat.intCast_div_eq_divInt]
      exact Rat.den_dvd m n
    have h2 := Int.le_of_dvd (by omega) h1
    exact_mod_cast h2
  have hmem : r ∈ {r : ℚ | |x - r| < (r.den : ℝ) ^ (-μ)} := by
    show |x - r| < _
    rw [hrx]
    exact hlt.trans_le (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 r.den_pos) hden (by linarith))
  have := hall r hmem
  rw [hrx] at this
  linarith

lemma key (hx : Irrational x) (μ : ℝ) :
    {r : ℚ | |x - r| < (r.den : ℝ) ^ (-μ)}.Infinite ↔
      ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < (n : ℝ) ^ (-μ) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exact ⟨fun _ => P_of_nonpos hx hμ, fun _ => Q_of_nonpos x hμ⟩
  · exact ⟨P_of_Q hx hμ, Q_of_P hx hμ⟩

end Irr

theorem irr_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent) :
    type_of% @ReaderCurveA.reading_irrationality_exponent := by
  intro x hxF hx
  have h2 := h x (F_le hxF) hx
  unfold ReaderCurveA.irrationalityExponent
  rw [sSup_image, ← h2]
  exact iSup_congr fun μ => iSup_congr_Prop (key hx μ) fun _ => rfl

/-! ## Polynomial approximation -/

lemma supNorm_le_iff (P : ℤ[X]) (H : ℝ) :
    P.supNorm ≤ H ↔ ∀ i, |((P.coeff i : ℤ) : ℝ)| ≤ H := by
  constructor
  · intro h i
    have := P.le_supNorm i
    rw [Int.norm_eq_abs] at this
    exact this.trans h
  · intro h
    obtain ⟨i, hi⟩ := P.exists_eq_supNorm
    rw [hi, Int.norm_eq_abs]
    exact h i

lemma abs_le_floor_iff (c : ℤ) (H : ℝ) (hH : 0 ≤ H) :
    |(c : ℝ)| ≤ H ↔ |c| ≤ (⌊H⌋₊ : ℤ) := by
  have e : |(c : ℝ)| = ((c.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e, ← Nat.le_floor_iff hH, Int.abs_eq_natAbs]
  exact Nat.cast_le.symm

lemma supNorm_le_natCast_iff (P : ℤ[X]) (N : ℕ) :
    P.supNorm ≤ (N : ℝ) ↔ ∀ i, |P.coeff i| ≤ (N : ℤ) := by
  rw [supNorm_le_iff]
  have := fun i => abs_le_floor_iff (P.coeff i) (N : ℝ) (Nat.cast_nonneg N)
  simp only [Nat.floor_natCast] at this
  simp only [this]

theorem poly_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation) :
    type_of% @ReaderCurveA.reading_polynomial_approximation := by
  intro x hxF hx d hd ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h x (F_le hxF) hx d hd ε hε),
    eventually_ge_atTop 1] with N hN hN1
  obtain ⟨h1, P, hP0, hPd, hPH, hPv⟩ := hN
  unfold ReaderCurveA.polyMin
  constructor
  · apply le_csInf
    · refine ⟨_, 1, one_ne_zero, by simp, fun i => ?_, rfl⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
      omega
    · rintro _ ⟨Q, hQ0, hQd, hQH, rfl⟩
      exact h1 Q hQ0 hQd ((supNorm_le_natCast_iff Q N).2 hQH)
  · refine csInf_le_of_le ?_ ⟨P, hP0, hPd, (supNorm_le_natCast_iff P N).1 hPH, rfl⟩ hPv
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, -, -, -, rfl⟩
    exact abs_nonneg _

/-! ## Simultaneous approximation -/

lemma iSup_le_norm {d : ℕ} (hd : 1 ≤ d) (x : ℕ → ℝ) (p : Fin d → ℤ) :
    (⨆ k : Fin d, |x (k.val + 1) - round (x (k.val + 1))|) ≤
      ‖fun i : Fin d => x (i.val + 1) - (p i : ℝ)‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ciSup_le fun k => (round_le _ (p k)).trans ?_
  have := norm_le_pi_norm (fun i : Fin d => x (i.val + 1) - (p i : ℝ)) k
  rwa [Real.norm_eq_abs] at this

lemma norm_round_le_iSup {d : ℕ} (x : ℕ → ℝ) :
    ‖fun i : Fin d => x (i.val + 1) - ((round (x (i.val + 1)) : ℤ) : ℝ)‖ ≤
      ⨆ k : Fin d, |x (k.val + 1) - round (x (k.val + 1))| := by
  rw [pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact le_ciSup (f := fun k : Fin d => |x (k.val + 1) - round (x (k.val + 1))|)
    (Set.finite_range _).bddAbove i

lemma natCast_toNat (q : ℤ) (hq : 0 ≤ q) : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hq]

theorem sim_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation) :
    type_of% @ReaderCurveA.reading_simultaneous_approximation := by
  intro x hxF hx d hd ε hε
  simp only [neg_div]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h x (F_le hxF) hx d hd ε hε),
    eventually_ge_atTop 1] with N hN hN1
  obtain ⟨h1, q, p, hq1, hqH, hv⟩ := hN
  unfold ReaderCurveA.simErr ReaderCurveA.distToInt
  constructor
  · refine le_csInf ⟨_, 1, le_rfl, hN1, rfl⟩ ?_
    rintro _ ⟨n, hn1, hnN, rfl⟩
    have := h1 (n : ℤ) (by exact_mod_cast hn1) (by exact_mod_cast hnN)
      (fun i => round ((n : ℝ) * x ^ (i.val + 1)))
    simp only [Int.cast_natCast] at this
    exact this.trans (norm_round_le_iSup (fun k => (n : ℝ) * x ^ k))
  · have hqN : q ≤ (N : ℤ) := by exact_mod_cast hqH
    refine csInf_le_of_le ?_ ⟨q.toNat, by omega, by omega, rfl⟩ ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨n, -, -, rfl⟩
      exact Real.iSup_nonneg fun _ => abs_nonneg _
    · rw [natCast_toNat q (by omega)]
      exact (iSup_le_norm hd (fun k => (q : ℝ) * x ^ k) p).trans hv


end TargetO.CurveApproxA
