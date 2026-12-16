import Mathlib
import Readings.PadicA
import Readings.PadicB
import Readings.PadicC
import ComparatorChallenges.PadicLogarithms

/-!
# Closure: p-adic logarithm bridge (family 382, target O)

Part 1 copies (and adapts to the challenge's `PadicComplex.IsLog`) the existence proof of an
`IsLog` function and the uniqueness argument from OpenAI's library
(`OAI/NumberTheory/Transcendence/PadicLogarithms/Log/{Series,Approximation,Basic}.lean`).
-/

noncomputable section

namespace TargetO.PadicLog

open Topology Filter PadicComplex

namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p

lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

lemma norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

lemma norm_natCast {n : ℕ} (hn : 0 < n) :
    ‖(n : K)‖ = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]

lemma inv_norm_natCast_le (n : ℕ) :
    ‖(n : K)‖⁻¹ ≤ (n : ℝ) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [norm_natCast p K hn, inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p))

lemma tendsto_pow_p : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p K)

variable {K}

omit p in
lemma summable_bound {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖x‖^(n+1)) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖x‖‖ < 1 from by simpa)
  simpa using (summable_nat_add_iff 1).mpr this

lemma norm_term_le {c : K} (hc : ‖c‖ ≤ 1) (x : K) (n : ℕ) :
    ‖c * x ^ (n+1) / ((n : K) + 1)‖ ≤ ((n : ℝ) + 1) * ‖x‖^(n+1) := by
  rw [norm_div, norm_mul, norm_pow, div_eq_inv_mul]
  nth_rw 2 [← one_mul (‖x‖^(n+1))]
  gcongr
  simpa using inv_norm_natCast_le p K (n+1)

lemma sum_series [CompleteSpace K] {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => (-1)^n * x^(n+1) / ((n : K) + 1)) :=
  (summable_bound h).of_norm_bounded fun n => norm_term_le p (by simp) x n

variable [CharZero K]

omit p in
lemma choose_shift {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m.choose (k+1) : K) = m * ((m-1).choose k : K) / ((k : K) + 1) := by
  cases m with
  | zero => cases hm
  | succ m =>
    rw [Nat.succ_sub_one]
    apply (eq_div_iff (show (k : K) + 1 ≠ 0 by exact_mod_cast k.succ_ne_zero)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm

lemma choose_limit (k : ℕ) :
    Tendsto (fun n => ((p^n-1).choose k : K)) atTop (𝓝 ((-1)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one, ← zero_sub]
    have little := ((tendsto_pow_p p K).mul ih).div_const ((k : K)+1)
    rw [zero_mul, zero_div] at little
    refine (little.sub ih).congr fun n => ?_
    have hp' : 0 < p^n := pow_pos hp.out.pos n
    rw [← Nat.cast_pow, ← choose_shift hp', Nat.choose_succ_right _ _ hp', Nat.cast_add,
      add_sub_cancel_left]

omit p in
lemma tsum_choose {m : ℕ} (hm : 0 < m) (x : K) :
    (∑' k : ℕ, ((m-1).choose k : K) * x^(k+1) / ((k : K) + 1)) =
    ((1+x)^m - 1) / m := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [add_comm 1 x, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [choose_shift hm]
    have : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show m-1 < k by omega)]

variable [CompleteSpace K] [IsUltrametricDist K]

lemma limit_series {x : K} (h : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => ((1+x) ^ (p^n) - 1) / (p : K)^n) atTop
      (𝓝 (∑' k : ℕ, (-1)^k * x^(k+1) / ((k : K)+1))) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_bound h)
    (fun k => ((choose_limit p k).mul_const (x^(k+1))).div_const ((k : K)+1))
    (Eventually.of_forall fun n k =>
      norm_term_le p (IsUltrametricDist.norm_natCast_le_one _ _) x k)).congr ?_
  intro n
  rw [tsum_choose (pow_pos hp.out.pos n), Nat.cast_pow]

/-- The logarithm series, used for arguments close to 1. -/
def localLog {L : Type*} [NormedField L] (x : L) : L :=
  ∑' k : ℕ, (-1)^k * (x-1)^(k+1) / ((k : L)+1)

omit [CharZero K] [IsUltrametricDist K] in
lemma hasSum_localLog {x : K} (h : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (-1)^k * x^(k+1) / ((k : K)+1)) (localLog (1+x)) := by
  rw [localLog, add_sub_cancel_left]
  exact (sum_series p h).hasSum

lemma tendsto_localLog {x : K} (h : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => (x ^ (p^n) - 1) / (p : K)^n) atTop (𝓝 (localLog x)) := by
  simpa only [localLog, add_sub_cancel] using limit_series p h

section
omit p [CharZero K] [CompleteSpace K]
open IsUltrametricDist

lemma norm_eq_of_sub_lt {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel, max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

lemma close_norm {x : K} (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_eq_of_sub_lt (x := x) (y := 1) (by simpa using hx)

lemma close_ne {x : K} (hx : ‖x-1‖ < 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [close_norm hx]; exact one_ne_zero)

lemma close_mul {r : ℝ} (hr : r ≤ 1) {x y : K} (hx : ‖x-1‖ < r) (hy : ‖y-1‖ < r) :
    ‖x*y-1‖ < r := by
  rw [show x*y-1 = (x-1)*y + (y-1) by ring]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ hy)
  rwa [norm_mul, close_norm (hy.trans_le hr), mul_one]

lemma close_inv {r : ℝ} (hr : r ≤ 1) {x : K} (hx : ‖x-1‖ < r) : ‖x⁻¹-1‖ < r := by
  have hne := close_ne (hx.trans_le hr)
  rwa [show x⁻¹-1 = -(x-1)/x by field_simp; ring, norm_div, norm_neg, close_norm (hx.trans_le hr),
    div_one]
end

lemma tendsto_pow_pow {x : K} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_p p K)).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), sub_add_cancel]

lemma localLog_mul {x y : K} (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) :
    localLog (x*y) = localLog x + localLog y := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_pow p hy)).add (tendsto_localLog p hy)
  rw [mul_one] at h
  refine tendsto_nhds_unique (tendsto_localLog p (close_mul le_rfl hx hy)) (h.congr fun n => ?_)
  rw [mul_pow]
  ring

end LogTheory

namespace LogTheory

/-- Approximation by balanced powers. -/
def Approximation (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : K), x ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : K) ^ z - 1‖ < r

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]

section Compact
variable [NormedAlgebra ℚ_[p] K]

lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩

lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact

lemma close_pow [IsUltrametricDist K] {r : ℝ} (hr : r ≤ 1)
    {x : K} (hx : ‖x-1‖ < r) (n : ℕ) : ‖x^n-1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact close_mul hr ih hx

open IntermediateField in
lemma approximation_of_algebraic [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    Approximation p K := by
  intro r hr x hx
  let L := ℚ_[p]⟮x⟯
  let y : L := AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  have hy : y ≠ 0 := fun h => hx (congrArg L.val h)
  obtain ⟨n, hn, z, hz⟩ := approximation_of_proper p r hr y hy
  refine ⟨n, hn, z, ?_⟩
  change ‖L.val _‖ < r at hz
  rw [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hz
  exact hz

lemma approximation_cp : Approximation p ℂ_[p] := by
  intro r hr x hx
  let ε := min r 1
  have hpos : 0 < ε := lt_min hr zero_lt_one
  have hle : ε ≤ 1 := min_le_right _ _
  have hx' := norm_pos_iff.mpr hx
  let f := algebraMap (PadicAlgCl p) ℂ_[p]
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (mul_pos hpos hx')
  have h1 : ‖f y / x - 1‖ < ε := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ hx', ← dist_eq_norm, dist_comm]
  have hfy : f y ≠ 0 := (div_ne_zero_iff.mp (close_ne (h1.trans_le hle))).1
  obtain ⟨n, hn, z, hz⟩ := approximation_of_algebraic p ε hpos y
    (fun h => hfy (by rw [h, map_zero]))
  have h2 : ‖f y ^ n * (p : ℂ_[p]) ^ z - 1‖ < ε := by
    have : ‖f (y ^ n * (p : PadicAlgCl p) ^ z - 1)‖ < ε := by
      change ‖((_ : PadicAlgCl p) : ℂ_[p])‖ < ε
      rwa [norm_extends]
    rwa [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at this
  have h := close_mul hle (close_pow hle (close_inv hle h1) n) h2
  rw [inv_div, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hfy] at h
  exact ⟨n, hn, z, h.trans_le (min_le_left ..)⟩

end LogTheory

open LogTheory

section Extension
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def small (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {x | ‖(x : K) - 1‖ < 1}
  mul_mem' := close_mul le_rfl
  inv_mem' {x} hx := by
    show ‖((x⁻¹ : Kˣ) : K) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val]
    exact close_inv le_rfl hx
  one_mem' := by show ‖(1 : K) - 1‖ < 1; simp

theorem injective_small (t : Kˣ) (ht : ‖(t : K)‖ < 1) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.zpowers t)).comp (small K).subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers t) x.val).mp hx)
  have heq : ‖(x.val : K)‖ = 1 := close_norm x.property
  rw [← hz, Units.val_zpow_eq_zpow_val, norm_zpow] at heq
  have : z = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr t.ne_zero) ht).injective
    exact heq.trans (zpow_zero _).symm
  apply Subtype.ext
  rw [← hz, this, zpow_zero]
  rfl

/-- Existence in a complete extension (copied from OpenAI's `PadicComplex.exists_log`). -/
theorem exists_log (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CharZero K] [CompleteSpace K] : ∃ f : K → K, IsLog p f := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let t := Units.mk0 (p : K) hpne
  let q := QuotientGroup.mk' (Subgroup.zpowers t)
  let g : Additive (small K) →+ K := AddMonoidHom.mk'
    (fun x => localLog (x.toMul.val : K))
    (fun x y => localLog_mul p x.toMul.property y.toMul.property)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom
    (M := Additive (small K)) (N := Additive (Kˣ ⧸ Subgroup.zpowers t))
    (MonoidHom.toAdditive (q.comp (small K).subtype))
    (by exact injective_small t (norm_p_lt_one p K)) g
  refine ⟨(fun x => if hx : x ≠ 0 then h (.ofMul (q (Units.mk0 x hx))) else 0), ?_⟩
  constructor
  · simp
  · intro x y hx hy
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy), Units.mk0_mul, map_mul,
      ← map_add]
    rfl
  · have : q t = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    rw [dite_eq_left hpne, this]
    exact h.map_zero
  · intro x hx
    have h' : ‖1+x-1‖ < 1 := by simpa
    rw [dite_eq_left (close_ne h')]
    have he := DFunLike.congr_fun hh (.ofMul ⟨Units.mk0 _ (close_ne h'), h'⟩)
    change h (.ofMul (q (Units.mk0 _ (close_ne h')))) = localLog (1+x) at he
    rw [he]
    exact hasSum_localLog p hx

end Extension

namespace IsLog

variable {K : Type*} [NormedField K] {p : ℕ} {f : K → K} (hf : PadicComplex.IsLog p f)
include hf

lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)

lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [one hf]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, one hf]

lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [pow hf]
  | negSucc n => simp [inv hf, pow hf]; ring

variable [hp : Fact p.Prime] [CharZero K]

lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), pow hf, zpow hf, hf.at_p, mul_zero,
    add_zero]

/-- Functoriality and uniqueness when the source has approximation. -/
lemma map {L : Type*} [NormedField L] [CharZero L] {g : L → L}
    (hg : PadicComplex.IsLog p g) (hap : Approximation p K) (i : K →+* L) (hi : Isometry i)
    (x : K) : i (f x) = g (i x) := by
  have small {y : K} (hy : ‖y-1‖ < 1) : i (f y) = g (i y) := by
    have h := (hf.series hy).map i hi.continuous
    rw [add_sub_cancel] at h
    simp only [Function.comp_def, map_div₀, map_add, map_mul, map_pow, map_natCast, map_neg,
      map_one] at h
    refine h.unique ?_
    have hy' : ‖i (y-1)‖ < 1 := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    have := hg.series hy'
    rwa [show 1 + i (y-1) = i y by rw [map_sub, map_one, add_sub_cancel]] at this
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, map_zero, hg.at_zero]
  obtain ⟨n, hn, z, hz⟩ := hap 1 zero_lt_one x hx
  have h := small hz
  rw [balanced hf hx, map_mul, map_mul, map_pow, map_zpow₀, map_natCast, map_natCast,
    balanced hg ((map_ne_zero i).mpr hx)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

lemma unique (hap : Approximation p K) {g} (hg : PadicComplex.IsLog p g) : f = g :=
  funext (map hf hg hap (.id K) isometry_id)

end IsLog

/-! ## The bridge: `PadicComplex.log` is the normalized logarithm -/

variable (p : ℕ) [Fact p.Prime]

/-- The challenge's `PadicComplex.log` satisfies `IsLog p`. -/
theorem isLog : PadicComplex.IsLog p (PadicComplex.log : ℂ_[p] → ℂ_[p]) :=
  Classical.epsilon_spec (exists_log (K := ℂ_[p]) p)

/-- `IsLog p` determines the function on `ℂ_[p]`. -/
theorem isLog_iff (f : ℂ_[p] → ℂ_[p]) : PadicComplex.IsLog p f ↔ f = PadicComplex.log :=
  ⟨fun h => IsLog.unique h (approximation_cp p) (isLog p), by rintro rfl; exact isLog p⟩


/-- Every nonzero element admits a balanced power in the disc around `1`. -/
theorem exists_datum {x : ℂ_[p]} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ z - 1‖ < 1 :=
  approximation_cp p 1 one_pos x hx

theorem log_balanced {x : ℂ_[p]} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    PadicComplex.log (x ^ n * (p : ℂ_[p]) ^ z) = n * PadicComplex.log x :=
  IsLog.balanced (isLog p) hx n z

/-! ### Reader A -/

theorem logSeriesA_eq {y : ℂ_[p]} (hy : ‖y - 1‖ < 1) :
    ReaderPadicA.logSeries p y = PadicComplex.log y := by
  have h := (isLog p).series hy
  rw [add_sub_cancel] at h
  unfold ReaderPadicA.logSeries
  refine HasSum.tsum_eq ?_
  convert h using 3 with k
  push_cast
  rfl

theorem logA_eq {x : ℂ_[p]} (hx : x ≠ 0) : ReaderPadicA.logp p x = PadicComplex.log x := by
  have hex : ∃ d : ℕ × ℤ, ReaderPadicA.LogData p x d := by
    obtain ⟨n, hn, z, hz⟩ := exists_datum p hx
    exact ⟨(n, z), hn, hz⟩
  rw [ReaderPadicA.logp, dite_eq_left hex]
  obtain ⟨hn, hd⟩ := Classical.choose_spec hex
  rw [logSeriesA_eq p hd, log_balanced p hx]
  have : ((Classical.choose hex).1 : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem logA_eq' : ∀ x : ℂ_[p], x ≠ 0 → ReaderPadicA.logp p x = PadicComplex.log x :=
  fun _ hx => logA_eq p hx

/-- A's `logp` coincides with `PadicComplex.log` everywhere (both are `0` at `0`). -/
theorem logA_eq_log : ReaderPadicA.logp p = PadicComplex.log := by
  funext x
  by_cases hx : x = 0
  · subst hx
    have hnex : ¬ ∃ d : ℕ × ℤ, ReaderPadicA.LogData p 0 d := by
      rintro ⟨d, hd, h⟩
      rw [zero_pow hd.ne', zero_mul, zero_sub, norm_neg, norm_one] at h
      exact lt_irrefl _ h
    rw [ReaderPadicA.logp, (isLog p).at_zero]
    exact dite_eq_right_of_eq_false (eq_false hnex)
  · exact logA_eq p hx

/-! ### Reader B -/

theorem logSeriesB_eq {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    ReaderPadicB.logSeries p z = PadicComplex.log (1 + z) := by
  have h := (isLog p).series hz
  unfold ReaderPadicB.logSeries
  refine HasSum.tsum_eq ?_
  convert h using 3 with k
  push_cast
  rfl

theorem logB_eq {x : ℂ_[p]} (hx : x ≠ 0) : ReaderPadicB.logp p x = PadicComplex.log x := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ (-m) - 1‖ < 1 := by
    obtain ⟨n, hn, z, hz⟩ := exists_datum p hx
    exact ⟨n, hn, -z, by rwa [neg_neg]⟩
  rw [ReaderPadicB.logp, dite_eq_left hex]
  have hn := hex.choose_spec.1
  have hd := hex.choose_spec.2.choose_spec
  rw [logSeriesB_eq p hd, add_sub_cancel, log_balanced p hx]
  have : (hex.choose : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem logB_eq' : ∀ x : ℂ_[p], x ≠ 0 → ReaderPadicB.logp p x = PadicComplex.log x :=
  fun _ hx => logB_eq p hx

/-- B's `logp` coincides with `PadicComplex.log` everywhere (both are `0` at `0`). -/
theorem logB_eq_log : ReaderPadicB.logp p = PadicComplex.log := by
  funext x
  by_cases hx : x = 0
  · subst hx
    have hnex : ¬ ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, ‖(0 : ℂ_[p]) ^ n * (p : ℂ_[p]) ^ (-m) - 1‖ < 1 := by
      rintro ⟨n, hn, m, h⟩
      rw [zero_pow hn.ne', zero_mul, zero_sub, norm_neg, norm_one] at h
      exact lt_irrefl _ h
    rw [ReaderPadicB.logp, (isLog p).at_zero]
    exact dite_eq_right_of_eq_false (eq_false hnex)
  · exact logB_eq p hx

/-! ### Reader C -/

open Classical in
/-- Any `IsPadicLog` function, corrected to `0` at `0`, satisfies the challenge's `IsLog`. -/
theorem isLog_of_isPadicLog {f : ℂ_[p] → ℂ_[p]} (hf : ReaderPadicC.IsPadicLog p f) :
    PadicComplex.IsLog p (fun x => if x = 0 then 0 else f x) := by
  have hpne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · simp
  · intro x y hx hy
    simp only [hx, hy, mul_ne_zero hx hy, ite_false]
    exact hf.hom x y hx hy
  · simp only [hpne, ite_false]; exact hf.at_p
  · intro x hx
    have h' : ‖1 + x - 1‖ < 1 := by simpa
    simp only [close_ne h', ite_false]
    have := hf.series (1 + x) h'
    rw [add_sub_cancel_left] at this
    convert this using 3 with k
    push_cast
    rfl

open Classical in
theorem logC_eq {f : ℂ_[p] → ℂ_[p]} (hf : ReaderPadicC.IsPadicLog p f) {x : ℂ_[p]}
    (hx : x ≠ 0) : f x = PadicComplex.log x := by
  have := congrFun ((isLog_iff p _).mp (isLog_of_isPadicLog p hf)) x
  simpa [hx] using this

theorem logC_eq' : ∀ f : ℂ_[p] → ℂ_[p], ReaderPadicC.IsPadicLog p f →
    ∀ x : ℂ_[p], x ≠ 0 → f x = PadicComplex.log x :=
  fun _ hf _ hx => logC_eq p hf hx

/-- `PadicComplex.log` is an `IsPadicLog` function, so C's claims are not vacuous. -/
theorem isPadicLog_log : ReaderPadicC.IsPadicLog p (PadicComplex.log : ℂ_[p] → ℂ_[p]) where
  series x hx := by
    have h := (isLog p).series hx
    rw [add_sub_cancel] at h
    convert h using 3 with k
    push_cast
    rfl
  hom x y hx hy := (isLog p).mul hx hy
  at_p := (isLog p).at_p

theorem exists_isPadicLog : ∃ f : ℂ_[p] → ℂ_[p], ReaderPadicC.IsPadicLog p f :=
  ⟨_, isPadicLog_log p⟩


/-! ## Coefficient fields: `ι(Q̄)` is the field of algebraic numbers in `ℂ_[p]` -/

open OAI.NumberTheory.Transcendence.PadicLogarithms

theorem isAlgebraic_of_mem_range (ι : AlgebraicClosure ℚ →+* ℂ_[p]) (a : AlgebraicClosure ℚ) :
    IsAlgebraic ℚ (ι a) :=
  (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic ℚ a).algHom ι.toRatAlgHom

theorem mem_cpAlg_of_mem_fieldRange (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {y : ℂ_[p]}
    (hy : y ∈ ι.fieldRange) : y ∈ cpAlg p := by
  obtain ⟨a, rfl⟩ := hy
  exact mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_range p ι a)

theorem mem_fieldRange_of_isAlgebraic (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {y : ℂ_[p]}
    (hy : IsAlgebraic ℚ y) : y ∈ ι.fieldRange := by
  have hint : IsIntegral ℚ y := hy.isIntegral
  set q := (minpoly ℚ y).map (algebraMap ℚ (AlgebraicClosure ℚ))
  have hf : q.Splits := IsAlgClosed.splits q
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hroot : (q.map ι).IsRoot y := by
    rw [Polynomial.map_map, show ι.comp (algebraMap ℚ (AlgebraicClosure ℚ)) = algebraMap ℚ ℂ_[p]
      from RingHom.ext_rat _ _, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ y
  obtain ⟨a, ha⟩ := hf.mem_range_of_isRoot hq0 hroot
  exact ⟨a, ha⟩

theorem mem_fieldRange_iff (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {y : ℂ_[p]} :
    y ∈ ι.fieldRange ↔ y ∈ cpAlg p :=
  ⟨mem_cpAlg_of_mem_fieldRange p ι, fun h =>
    mem_fieldRange_of_isAlgebraic p ι (mem_algebraicClosure_iff.mp h)⟩

/-- Transfer of algebraic independence along a compatible injective map of coefficient rings. -/
theorem algIndep_transfer {S T : Type*} [CommRing S] [CommRing T] [Algebra S ℂ_[p]]
    [Algebra T ℂ_[p]] {κ : Type*} {x : κ → ℂ_[p]} (f : S →+* T) (hf : Function.Injective f)
    (hc : ∀ s, algebraMap T ℂ_[p] (f s) = algebraMap S ℂ_[p] s)
    (h : AlgebraicIndependent T x) : AlgebraicIndependent S x :=
  AlgebraicIndependent.of_ringHom_of_comp_eq (g := RingHom.id ℂ_[p]) f h hf (RingHom.ext hc)

/-- Inclusion of subrings of `ℂ_[p]` given by a membership implication. -/
def incl {S T : Type*} [SetLike S ℂ_[p]] [SetLike T ℂ_[p]] [SubringClass S ℂ_[p]]
    [SubringClass T ℂ_[p]] (A : S) (B : T) (h : ∀ y, y ∈ A → y ∈ B) : A →+* B where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem incl_injective {S T : Type*} [SetLike S ℂ_[p]] [SetLike T ℂ_[p]] [SubringClass S ℂ_[p]]
    [SubringClass T ℂ_[p]] (A : S) (B : T) (h : ∀ y, y ∈ A → y ∈ B) :
    Function.Injective (incl p A B h) :=
  fun _ _ hab => Subtype.ext (congrArg Subtype.val hab :)

theorem algIndep_fieldRange_iff (ι : AlgebraicClosure ℚ →+* ℂ_[p]) {κ : Type*}
    {x : κ → ℂ_[p]} : AlgebraicIndependent ι.fieldRange x ↔ AlgebraicIndependent (cpAlg p) x :=
  ⟨algIndep_transfer p (incl p (cpAlg p) ι.fieldRange fun _ h => (mem_fieldRange_iff p ι).mpr h)
      (incl_injective p _ _ _) (fun _ => rfl),
    algIndep_transfer p (incl p ι.fieldRange (cpAlg p) fun _ h => (mem_fieldRange_iff p ι).mp h)
      (incl_injective p _ _ _) (fun _ => rfl)⟩

theorem algIndep_range_iff (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]) {κ : Type*}
    {x : κ → ℂ_[p]} :
    AlgebraicIndependent (↥(ι.range : Subalgebra ℚ ℂ_[p])) x ↔
      AlgebraicIndependent (cpAlg p) x := by
  have hmem : ∀ y, y ∈ ι.range ↔ y ∈ ι.toRingHom.fieldRange := fun y =>
    ⟨fun ⟨a, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha⟩⟩
  exact ⟨algIndep_transfer p (incl p (cpAlg p) ι.range fun y h =>
      (hmem y).mpr ((mem_fieldRange_iff p ι.toRingHom).mpr h))
      (incl_injective p _ _ _) (fun _ => rfl),
    algIndep_transfer p (incl p ι.range (cpAlg p) fun y h =>
      (mem_fieldRange_iff p ι.toRingHom).mp ((hmem y).mp h))
      (incl_injective p _ _ _) (fun _ => rfl)⟩

end TargetO.PadicLog

namespace TargetO.PadicLog
open OAI.NumberTheory.Transcendence.PadicLogarithms

/-! ## Claim 1 (`reading_logs_indep`): frozen ⇒ readings -/

theorem logs_indep_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms) :
    type_of% @ReaderPadicA.reading_logs_indep := by
  intro p _ ι s α hα hL
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  have hfun : (fun i => ReaderPadicA.logp p (ι (α i))) =
      PadicComplex.log ∘ (fun i => ι (α i)) := funext fun i => logA_eq p (hne i)
  rw [hfun] at hL ⊢
  exact (algIndep_fieldRange_iff p ι).mpr
    (h p (Fin s) _ hne (fun i => isAlgebraic_of_mem_range p ι (α i)) hL)

theorem logs_indep_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms) :
    type_of% @ReaderPadicB.reading_logs_indep := by
  intro p _ ι s α hα hL
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  have hfun : (fun i => ReaderPadicB.logp p (ι (α i))) =
      PadicComplex.log ∘ (fun i => ι (α i)) := funext fun i => logB_eq p (hne i)
  rw [hfun] at hL ⊢
  exact (algIndep_fieldRange_iff p ι).mpr
    (h p (Fin s) _ hne (fun i => isAlgebraic_of_mem_range p ι (α i)) hL)

theorem logs_indep_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms) :
    type_of% @ReaderPadicC.reading_logs_indep := by
  intro p _ ι log hlog s α hα hL
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  have hfun : (fun i => log (ι (α i))) =
      PadicComplex.log ∘ (fun i => ι (α i)) := funext fun i => logC_eq p hlog (hne i)
  rw [hfun] at hL ⊢
  exact (algIndep_range_iff p ι).mpr
    (h p (Fin s) _ hne (fun i => isAlgebraic_of_mem_range p ι.toRingHom (α i)) hL)


/-! ## Claim 6 (`reading_padic_four_exp`): frozen ⇒ readings -/

/-- A's `expp` is literally Mathlib's `NormedSpace.exp` (termwise equal `tsum`s), everywhere. -/
theorem expp_eq (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) :
    ReaderPadicA.expp p z = NormedSpace.exp z := by
  rw [NormedSpace.exp_eq_tsum_rat, ReaderPadicA.expp]
  congr 1
  funext n
  rw [Rat.smul_def]
  push_cast
  rw [div_eq_inv_mul]

/-- C's `IsPadicExp` pins `E` on the disc: there `E = NormedSpace.exp`. -/
theorem isPadicExp_eq (p : ℕ) [Fact p.Prime] {E : ℂ_[p] → ℂ_[p]} (hE : ReaderPadicC.IsPadicExp p E)
    {z : ℂ_[p]} (hz : ‖z‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) : E z = NormedSpace.exp z := by
  rw [← expp_eq, ReaderPadicA.expp, (hE.series z hz).tsum_eq.symm]

theorem expRadius_eq (p : ℕ) :
    PadicComplex.expRadius p = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  rw [PadicComplex.expRadius, neg_div]

theorem four_exp_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials) :
    type_of% @ReaderPadicA.reading_padic_four_exp := by
  intro p _ x y hx hy hconv
  obtain ⟨i, j, hij⟩ := h p x y hx hy hconv
  exact ⟨i, j, by rwa [expp_eq]⟩

theorem four_exp_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials) :
    type_of% @ReaderPadicB.reading_padic_four_exp := by
  intro p _ x y hx hy hconv
  exact h p x y hx hy (fun i j => by rw [expRadius_eq]; exact hconv i j)

theorem four_exp_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials) :
    type_of% @ReaderPadicC.reading_padic_four_exp := by
  intro p _ E hE x y hx hy hconv
  obtain ⟨i, j, hij⟩ := h p x y hx hy (fun i j => by rw [expRadius_eq]; exact hconv i j)
  exact ⟨i, j, by rw [isPadicExp_eq p hE (hconv i j)]; exact hij⟩

/-! ## Claim 7 (`reading_poly_measure`): frozen ⇒ readings -/

theorem poly_measure_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure) :
    type_of% @ReaderPadicA.reading_poly_measure := by
  intro p _ ι s α hα hL k hk
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  have hfun : (fun i => ReaderPadicA.logp p (ι (α i))) =
      PadicComplex.log ∘ (fun i => ι (α i)) := funext fun i => logA_eq p (hne i)
  rw [hfun] at hL ⊢
  obtain ⟨C, hC, H₀, hH⟩ :=
    h p (Fin s) _ hne (fun i => isAlgebraic_of_mem_range p ι (α i)) hL k hk
  refine ⟨C, hC, H₀, fun H hH₀ A hA hdeg hcoef => hH H hH₀ A hA hdeg fun m => ?_⟩
  rw [Int.norm_eq_abs]
  exact_mod_cast hcoef m

theorem poly_measure_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure) :
    type_of% @ReaderPadicB.reading_poly_measure := by
  intro p _ ι s α hα hL k hk
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  have hfun : (fun i => ReaderPadicB.logp p (ι (α i))) =
      PadicComplex.log ∘ (fun i => ι (α i)) := funext fun i => logB_eq p (hne i)
  rw [hfun] at hL ⊢
  obtain ⟨C, hC, H₀, hH⟩ :=
    h p (Fin s) _ hne (fun i => isAlgebraic_of_mem_range p ι (α i)) hL k hk
  refine ⟨C, hC, H₀, fun H hH₀ A hA hdeg hcoef => ?_⟩
  obtain ⟨h1, h2⟩ := hH H hH₀ A hA hdeg fun m => by
    rw [Int.norm_eq_abs]
    exact_mod_cast hcoef m
  exact ⟨norm_ne_zero_iff.mpr h1, h2⟩

theorem eval_map_int {σ : Type*} (p : ℕ) [Fact p.Prime] (v : σ → ℂ_[p])
    (A : MvPolynomial σ ℤ) :
    MvPolynomial.eval v (MvPolynomial.map (Int.castRingHom ℂ_[p]) A) =
      MvPolynomial.aeval v A := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  congr 1
  exact RingHom.ext_int _ _

theorem poly_measure_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure) :
    type_of% @ReaderPadicC.reading_poly_measure := by
  intro p _ ι log hlog s α hα hL k hk
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  have hfun : (fun i => log (ι (α i))) =
      PadicComplex.log ∘ (fun i => ι (α i)) := funext fun i => logC_eq p hlog (hne i)
  rw [hfun] at hL ⊢
  obtain ⟨C, hC, H₀, hH⟩ :=
    h p (Fin s) _ hne (fun i => isAlgebraic_of_mem_range p ι.toRingHom (α i)) hL k hk
  refine ⟨C, hC, H₀, fun H hH₀ A hA hdeg hcoef => ?_⟩
  simp only [eval_map_int]
  have hH0 : 0 ≤ H := by
    obtain ⟨m, hm⟩ : A.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h0 => hA (MvPolynomial.support_eq_empty.mp h0)
    exact (abs_nonneg _).trans (hcoef m hm)
  refine hH H hH₀ A hA hdeg fun m => ?_
  by_cases hm : m ∈ A.support
  · rw [Int.norm_eq_abs]; exact hcoef m hm
  · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact hH0


/-! ## Converses (readings ⇒ frozen) -/

/-- An embedding of `Q̄` into `ℂ_[p]` exists. -/
def emb (p : ℕ) [Fact p.Prime] : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift

/-- Reduce the frozen claim 1 (arbitrary index type) to finite tuples. -/
theorem frozen_logs_indep_of_fin (p : ℕ) [Fact p.Prime]
    (P : ∀ (s : ℕ) (b : Fin s → ℂ_[p]), (∀ i, b i ≠ 0) → (∀ i, IsAlgebraic ℚ (b i)) →
      LinearIndependent ℚ (PadicComplex.log ∘ b) →
      AlgebraicIndependent (cpAlg p) (PadicComplex.log ∘ b))
    (ι : Type) (a : ι → ℂ_[p]) (ha : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hL : LinearIndependent ℚ (PadicComplex.log ∘ a)) :
    AlgebraicIndependent (cpAlg p) (PadicComplex.log ∘ a) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  have := ht.to_subtype
  let e := (Finite.equivFin t).symm
  have hb := P _ (fun k => a (e k)) (fun k => ha _) (fun k => halg _)
    (hL.comp (fun k => (e k).1) (Subtype.val_injective.comp e.injective))
  have := hb.comp e.symm e.symm.injective
  convert this using 1
  funext i
  simp only [Function.comp, Equiv.apply_symm_apply]

/-- Express a finite algebraic tuple through `emb p`. -/
theorem exists_preimage (p : ℕ) [Fact p.Prime] {s : ℕ} (b : Fin s → ℂ_[p])
    (hb : ∀ i, b i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (b i)) :
    ∃ α : Fin s → AlgebraicClosure ℚ, (∀ i, α i ≠ 0) ∧ b = fun i => emb p (α i) := by
  choose α hα using fun i => mem_fieldRange_of_isAlgebraic p (emb p).toRingHom (halg i)
  refine ⟨α, fun i h0 => hb i ?_, funext fun i => (hα i).symm⟩
  rw [← hα i, h0]
  exact map_zero _

theorem logs_indep_of_A (hr : type_of% @ReaderPadicA.reading_logs_indep) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms := by
  intro p _
  refine frozen_logs_indep_of_fin p fun s b hb halg hL => ?_
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  set j := (emb p).toRingHom
  have hfun : (fun i => ReaderPadicA.logp p (j (α i))) =
      PadicComplex.log ∘ (fun i => j (α i)) := funext fun i => logA_eq p (hb i)
  have r := hr p j α hα (by rw [hfun]; exact hL)
  rw [hfun] at r
  exact (algIndep_fieldRange_iff p j).mp r

theorem logs_indep_of_B (hr : type_of% @ReaderPadicB.reading_logs_indep) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms := by
  intro p _
  refine frozen_logs_indep_of_fin p fun s b hb halg hL => ?_
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  set j := (emb p).toRingHom
  have hfun : (fun i => ReaderPadicB.logp p (j (α i))) =
      PadicComplex.log ∘ (fun i => j (α i)) := funext fun i => logB_eq p (hb i)
  have r := hr p j s α hα (by rw [hfun]; exact hL)
  rw [hfun] at r
  exact (algIndep_fieldRange_iff p j).mp r

theorem logs_indep_of_C (hr : type_of% @ReaderPadicC.reading_logs_indep) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms := by
  intro p _
  refine frozen_logs_indep_of_fin p fun s b hb halg hL => ?_
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  exact (algIndep_range_iff p (emb p)).mp
    (hr p (emb p) PadicComplex.log (isPadicLog_log p) s α hα hL)

/-! ### The exponential series converges on the disc (copied from OpenAI's `Log/Exp.lean`) -/

section ExpDisc
open NormedSpace
variable (p : ℕ) [hp : Fact p.Prime]

lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

lemma expRadius_pos : 0 < PadicComplex.expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _

lemma expRadius_lt_one : PadicComplex.expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))

lemma expRadius_pow : PadicComplex.expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [PadicComplex.expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]

lemma norm_factorial (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) :
    ‖(n.factorial : K)‖ =
      PadicComplex.expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [LogTheory.norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]

lemma le_norm_factorial (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) :
    PadicComplex.expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))

lemma le_radius :
    ENNReal.ofReal (PadicComplex.expRadius p) ≤ (expSeries ℚ_[p] ℂ_[p]).radius := by
  change ((PadicComplex.expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p ℚ_[p] n))
    (norm_nonneg _)

lemma mem_exp_ball {x : ℂ_[p]} (hx : ‖x‖ < PadicComplex.expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] ℂ_[p]).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p)

lemma hasSum_exp {x : ℂ_[p]} (hx : ‖x‖ < PadicComplex.expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball p hx)

/-- `NormedSpace.exp` is an `IsPadicExp` function, so C's claim 6 is not vacuous. -/
theorem isPadicExp_exp : ReaderPadicC.IsPadicExp p (NormedSpace.exp : ℂ_[p] → ℂ_[p]) where
  series x hx := by
    rw [← expRadius_eq] at hx
    exact hasSum_exp p hx

end ExpDisc

theorem four_exp_of_A (hr : type_of% @ReaderPadicA.reading_padic_four_exp) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials := by
  intro p _ x y hx hy hconv
  obtain ⟨i, j, hij⟩ := hr p x y hx hy hconv
  exact ⟨i, j, by rwa [expp_eq] at hij⟩

theorem four_exp_of_B (hr : type_of% @ReaderPadicB.reading_padic_four_exp) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials := by
  intro p _ x y hx hy hconv
  exact hr p x y hx hy (fun i j => by rw [← expRadius_eq]; exact hconv i j)

theorem four_exp_of_C (hr : type_of% @ReaderPadicC.reading_padic_four_exp) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.fourExponentials := by
  intro p _ x y hx hy hconv
  exact hr p NormedSpace.exp (isPadicExp_exp p) x y hx hy
    (fun i j => by rw [ReaderPadicC.expRadius, ← expRadius_eq]; exact hconv i j)


/-! ### Claim 7 converses -/

/-- The frozen measure statement for `Fin s`-indexed tuples. -/
def MeasureFin (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (b : Fin s → ℂ_[p]), (∀ i, b i ≠ 0) → (∀ i, IsAlgebraic ℚ (b i)) →
    LinearIndependent ℚ (PadicComplex.log ∘ b) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial (Fin s) ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        MvPolynomial.aeval (PadicComplex.log ∘ b) A ≠ 0 ∧
        -Real.logb 2 ‖MvPolynomial.aeval (PadicComplex.log ∘ b) A‖ ≤
          (2 : ℝ) ^ (Real.logb 2 H ^ C)

theorem frozen_measure_of_fin (P : ∀ (p : ℕ) [Fact p.Prime], MeasureFin p) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure := by
  intro p _ ι _ a ha halg hL k hk
  let e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  have hL' : LinearIndependent ℚ (PadicComplex.log ∘ (a ∘ e.symm)) :=
    hL.comp e.symm e.symm.injective
  obtain ⟨C, hC, H₀, hH⟩ := P p _ (a ∘ e.symm) (fun _ => ha _) (fun _ => halg _) hL' k hk
  refine ⟨C, hC, H₀, fun H hH₀ A hA hdeg hcoef => ?_⟩
  have hev : MvPolynomial.aeval (PadicComplex.log ∘ (a ∘ e.symm)) (MvPolynomial.rename e A) =
      MvPolynomial.aeval (PadicComplex.log ∘ a) A := by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext i
    simp
  have hA' : MvPolynomial.rename e A ≠ 0 := fun h0 =>
    hA (MvPolynomial.rename_injective e e.injective (by rw [h0, map_zero]))
  have hdeg' : (MvPolynomial.rename e A).totalDegree ≤ k :=
    (MvPolynomial.totalDegree_rename_le _ _).trans hdeg
  have hcoef' : ∀ m, ‖(MvPolynomial.rename e A).coeff m‖ ≤ H := by
    intro m
    have hm : m = Finsupp.mapDomain e (Finsupp.mapDomain e.symm m) := by
      rw [← Finsupp.mapDomain_comp]
      simp
    rw [hm, MvPolynomial.coeff_rename_mapDomain e e.injective]
    exact hcoef _
  have := hH H hH₀ _ hA' hdeg' hcoef'
  rwa [hev] at this

theorem poly_measure_of_A (hr : type_of% @ReaderPadicA.reading_poly_measure) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure := by
  refine frozen_measure_of_fin fun p _ s b hb halg hL k hk => ?_
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  set j := (emb p).toRingHom
  have hfun : (fun i => ReaderPadicA.logp p (j (α i))) =
      PadicComplex.log ∘ (fun i => j (α i)) := funext fun i => logA_eq p (hb i)
  have r := hr p j α hα (by rw [hfun]; exact hL) k hk
  rw [hfun] at r
  obtain ⟨C, hC, H₀, hH⟩ := r
  refine ⟨C, hC, H₀, fun H hH₀ A hA hdeg hcoef => hH H hH₀ A hA hdeg fun m => ?_⟩
  have := hcoef m
  rw [Int.norm_eq_abs] at this
  exact_mod_cast this

theorem poly_measure_of_B (hr : type_of% @ReaderPadicB.reading_poly_measure) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure := by
  refine frozen_measure_of_fin fun p _ s b hb halg hL k hk => ?_
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  set j := (emb p).toRingHom
  have hfun : (fun i => ReaderPadicB.logp p (j (α i))) =
      PadicComplex.log ∘ (fun i => j (α i)) := funext fun i => logB_eq p (hb i)
  have r := hr p j s α hα (by rw [hfun]; exact hL) k hk
  rw [hfun] at r
  obtain ⟨C, hC, H₀, hH⟩ := r
  refine ⟨C, hC, H₀, fun H hH₀ A hA hdeg hcoef => ?_⟩
  obtain ⟨h1, h2⟩ := hH H hH₀ A hA hdeg fun m => by
    have := hcoef m
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
  exact ⟨norm_ne_zero_iff.mp h1, h2⟩

theorem poly_measure_of_C (hr : type_of% @ReaderPadicC.reading_poly_measure) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure := by
  refine frozen_measure_of_fin fun p _ s b hb halg hL k hk => ?_
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  obtain ⟨C, hC, H₀, hH⟩ :=
    hr p (emb p) PadicComplex.log (isPadicLog_log p) s α hα hL k hk
  refine ⟨C, hC, H₀, fun H hH₀ A hA hdeg hcoef => ?_⟩
  have := hH H hH₀ A hA hdeg fun m _ => by
    have := hcoef m
    rwa [Int.norm_eq_abs] at this
  simp only [eval_map_int] at this
  exact this

end TargetO.PadicLog
