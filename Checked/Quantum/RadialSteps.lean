import Checked.Quantum.FrobCert
import Checked.Quantum.RadialCompare
/-!
# H₂⁺ route step 4 (iii): validated Taylor steps of the radial system past ξ = 2 (run 2026-12-02T0228Z)

The regular radial system L′ = P/(t² − 1), P′ = −(4t − kt² + A)L (`RadialGlobal.vf`) on a step [t₀, t₀ + h],
t₀ ≥ 2, in the scaled variable σ = (t − t₀)/h ∈ [0, 1] is the flux equation of `FluxSeries` with
w = (t₀² − 1, 2t₀h, h²) and v = (h²(4t₀ − kt₀² + A), h³(4 − 2kt₀), −h⁴k) (`prm`); scaling keeps the coefficients
of order one, so outward rounding to 2⁻²⁰⁰ costs nothing.

* `ec`: the coefficients from the data (e₀, e₁); `ec_rec` (the recurrence `FluxSeries.Rec`), `ec_lin` (linear in the
  data);
* `trun`, `trun_sound`: the recurrence on intervals with the partial sums ∑ eⱼ and ∑ (j + 1)eⱼ₊₁, outward-rounded;
* `geom_shift`: |e_{n+M}| ≤ C qⁿ for every n from the four computed coefficients e_M … e_{M+3} and the recurrence
  (`GeomBound.geom_bound` with the constants `gα` … `gδ`, checked as one rational inequality);
* `step_real`: for any solution f of the system on [2, T], f(t₀ + h) is the combination of the two basis columns
  (data (1, 0) and (0, 1)) with weights L(t₀) and hP(t₀)/(t₀² − 1) (the series solves the system, `flux_hasDerivAt`,
  and equals f by uniqueness, `unique_from`);
* `boxStep`, `boxStep_sound`: the same on intervals: a box holding f(t₀) is mapped to a box holding f(t₀ + h);
* `frobBox`, `frobBox_sound`: an enclosure of the Frobenius state (RL(1), RL′(1)) at ξ = 2, with the derivative partial sum.

No floating point; the numbers are in `RadialCert`.
Promoted from `Work/Quantum/RadialSteps.lean` (run 2026-12-02T1028Z).
-/

namespace Checked.Quantum.RadialSteps
open Set Filter Topology
open Checked.Quantum.AngularCert Checked.Quantum.FrobCert
open Checked.Quantum.FluxSeries (Rec d1 flux_hasDerivAt)
open Checked.Quantum.RadialGlobal (vf)
open Checked.Quantum.RadialStart (RL RLd)

/-! ## The scaled step and its coefficients -/

/-- Rational parameters of one scaled step. -/
structure Prm where
  w0 : ℚ
  w1 : ℚ
  w2 : ℚ
  v0 : ℚ
  v1 : ℚ
  v2 : ℚ

/-- The step from t₀ by h at (k, A). -/
def prm (k A t0 h : ℚ) : Prm :=
  ⟨t0 ^ 2 - 1, 2 * t0 * h, h ^ 2, h ^ 2 * (4 * t0 - k * t0 ^ 2 + A), h ^ 3 * (4 - 2 * k * t0), -(h ^ 4 * k)⟩

noncomputable def e2v (p : Prm) (x y : ℝ) : ℝ := -((p.w1 : ℝ) * y + (p.v0 : ℝ) * x) / (2 * (p.w0 : ℝ))

noncomputable def e3v (p : Prm) (x y : ℝ) : ℝ :=
  -(4 * (p.w1 : ℝ) * e2v p x y + (2 * (p.w2 : ℝ) + (p.v0 : ℝ)) * y + (p.v1 : ℝ) * x) / (6 * (p.w0 : ℝ))

/-- The coefficients of the series solution with e₀ = x, e₁ = y. -/
noncomputable def ec (p : Prm) (x y : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | 2 => e2v p x y
  | 3 => e3v p x y
  | n + 4 => -((p.w1 : ℝ) * ((n : ℝ) + 3) ^ 2 * ec p x y (n + 3)
      + ((p.w2 : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 3) + (p.v0 : ℝ)) * ec p x y (n + 2)
      + (p.v1 : ℝ) * ec p x y (n + 1) + (p.v2 : ℝ) * ec p x y n) / ((p.w0 : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 4))

theorem ec_succ4 (p : Prm) (x y : ℝ) (n : ℕ) : ec p x y (n + 4) =
    -((p.w1 : ℝ) * ((n : ℝ) + 3) ^ 2 * ec p x y (n + 3)
      + ((p.w2 : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 3) + (p.v0 : ℝ)) * ec p x y (n + 2)
      + (p.v1 : ℝ) * ec p x y (n + 1) + (p.v2 : ℝ) * ec p x y n) / ((p.w0 : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  rw [ec]

theorem ec_rec (p : Prm) (hw : (p.w0 : ℝ) ≠ 0) (x y : ℝ) :
    Rec (p.w0 : ℝ) p.w1 p.w2 p.v0 p.v1 p.v2 (ec p x y) where
  r0 := by simp only [ec, e2v]; field_simp; ring
  r1 := by simp only [ec, e3v, e2v]; field_simp; ring
  rn n := by
    have h : ((p.w0 : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hw ?_) ?_ <;> positivity
    have e := ec_succ4 p x y n
    rw [eq_div_iff h] at e
    linear_combination e

theorem ec_lin (p : Prm) (x y : ℝ) : ∀ n, ec p x y n = x * ec p 1 0 n + y * ec p 0 1 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [ec]
    | 1, _ => simp [ec]
    | 2, _ => simp only [ec, e2v]; ring
    | 3, _ => simp only [ec, e3v, e2v]; ring
    | m + 4, ih =>
      rw [ec_succ4, ec_succ4 p 1 0, ec_succ4 p 0 1, ih (m + 3) (by omega), ih (m + 2) (by omega),
        ih (m + 1) (by omega), ih m (by omega)]
      ring

/-! ## The recurrence on intervals -/

/-- A point interval. -/
def pt (c : ℚ) : Iv := ⟨c, c⟩

theorem mem_pt' (c : ℚ) : Iv.mem (c : ℝ) (pt c) := ⟨le_rfl, le_rfl⟩

/-- Enclosures of eₙ … eₙ₊₃ and of the partial sums ∑_{j<n} eⱼ, ∑_{j<n} (j + 1) eⱼ₊₁. -/
structure St4 where
  e0 : Iv
  e1 : Iv
  e2 : Iv
  e3 : Iv
  s0 : Iv
  s1 : Iv

def tstart (p : Prm) (X Y : Iv) : St4 :=
  let E2 := rnd (imul (pt (-1 / (2 * p.w0))) (iadd (imul (pt p.w1) Y) (imul (pt p.v0) X)))
  ⟨X, Y, E2, rnd (imul (pt (-1 / (6 * p.w0)))
    (iadd (iadd (imul (pt (4 * p.w1)) E2) (imul (pt (2 * p.w2 + p.v0)) Y)) (imul (pt p.v1) X))), pt 0, pt 0⟩

def tstep (p : Prm) (n : ℕ) (st : St4) : St4 :=
  let num := iadd (iadd (iadd (imul (pt (p.w1 * ((n : ℚ) + 3) ^ 2)) st.e3)
    (imul (pt (p.w2 * ((n : ℚ) + 2) * ((n : ℚ) + 3) + p.v0)) st.e2)) (imul (pt p.v1) st.e1)) (imul (pt p.v2) st.e0)
  ⟨st.e1, st.e2, st.e3, rnd (imul (pt (-1 / (p.w0 * ((n : ℚ) + 3) * ((n : ℚ) + 4)))) num),
    rnd (iadd st.s0 st.e0), rnd (iadd st.s1 (imul (pt ((n : ℚ) + 1)) st.e1))⟩

def trun (p : Prm) (X Y : Iv) : ℕ → St4
  | 0 => tstart p X Y
  | n + 1 => tstep p n (trun p X Y n)

def InvT (p : Prm) (x y : ℝ) (n : ℕ) (st : St4) : Prop :=
  Iv.mem (ec p x y n) st.e0 ∧ Iv.mem (ec p x y (n + 1)) st.e1 ∧ Iv.mem (ec p x y (n + 2)) st.e2 ∧
    Iv.mem (ec p x y (n + 3)) st.e3 ∧ Iv.mem (∑ j ∈ Finset.range n, ec p x y j) st.s0 ∧
    Iv.mem (∑ j ∈ Finset.range n, d1 (ec p x y) j) st.s1

theorem trun_sound (p : Prm) {X Y : Iv} {x y : ℝ} (hx : Iv.mem x X) (hy : Iv.mem y Y) :
    ∀ n, InvT p x y n (trun p X Y n) := by
  intro n
  induction n with
  | zero =>
    have h2 : Iv.mem (ec p x y 2)
        (rnd (imul (pt (-1 / (2 * p.w0))) (iadd (imul (pt p.w1) Y) (imul (pt p.v0) X)))) := by
      refine mem_rnd ?_
      have := mem_mul (mem_pt' (-1 / (2 * p.w0))) (mem_add (mem_mul (mem_pt' p.w1) hy) (mem_mul (mem_pt' p.v0) hx))
      convert this using 1
      simp only [ec, e2v]; push_cast; ring
    simp only [trun, tstart]
    refine ⟨hx, hy, h2, ?_, ?_, ?_⟩
    · refine mem_rnd ?_
      have := mem_mul (mem_pt' (-1 / (6 * p.w0))) (mem_add (mem_add (mem_mul (mem_pt' (4 * p.w1)) h2)
        (mem_mul (mem_pt' (2 * p.w2 + p.v0)) hy)) (mem_mul (mem_pt' p.v1) hx))
      convert this using 1
      simp only [ec, e3v]; push_cast; ring
    · simp [Iv.mem, pt]
    · simp [Iv.mem, pt]
  | succ n ih =>
    obtain ⟨i0, i1, i2, i3, is0, is1⟩ := ih
    simp only [trun, tstep]
    refine ⟨i1, i2, i3, ?_, ?_, ?_⟩
    · have hnum := mem_add (mem_add (mem_add (mem_mul (mem_pt' (p.w1 * ((n : ℚ) + 3) ^ 2)) i3)
        (mem_mul (mem_pt' (p.w2 * ((n : ℚ) + 2) * ((n : ℚ) + 3) + p.v0)) i2)) (mem_mul (mem_pt' p.v1) i1))
        (mem_mul (mem_pt' p.v2) i0)
      have := mem_rnd (mem_mul (mem_pt' (-1 / (p.w0 * ((n : ℚ) + 3) * ((n : ℚ) + 4)))) hnum)
      convert this using 1
      rw [show n + 1 + 3 = n + 4 by ring, ec_succ4]
      push_cast; ring
    · have := mem_rnd (mem_add is0 i0)
      convert this using 1
      rw [Finset.sum_range_succ]
    · have := mem_rnd (mem_add is1 (mem_mul (mem_pt' ((n : ℚ) + 1)) i1))
      convert this using 1
      rw [Finset.sum_range_succ]
      simp only [d1]
      push_cast; ring

/-! ## The geometric bound past index M -/

def gα (p : Prm) : ℚ := p.w1 / p.w0
def gβ (p : Prm) (M : ℕ) : ℚ := (p.w2 + |p.v0| / (((M : ℚ) + 3) * ((M : ℚ) + 4))) / p.w0
def gγ (p : Prm) (M : ℕ) : ℚ := |p.v1| / (p.w0 * ((M : ℚ) + 3) * ((M : ℚ) + 4))
def gδ (p : Prm) (M : ℕ) : ℚ := |p.v2| / (p.w0 * ((M : ℚ) + 3) * ((M : ℚ) + 4))

/-- One step of the recurrence in absolute values, uniform from index M on. -/
theorem rec_abs {W0 W1 W2 V0 V1 V2 : ℝ} (hW0 : 0 < W0) (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) {M m : ℕ} (hm : M ≤ m)
    {e4 e3 e2 e1 e0 : ℝ}
    (he : e4 = -(W1 * ((m : ℝ) + 3) ^ 2 * e3 + (W2 * ((m : ℝ) + 2) * ((m : ℝ) + 3) + V0) * e2 + V1 * e1 + V2 * e0)
      / (W0 * ((m : ℝ) + 3) * ((m : ℝ) + 4))) :
    |e4| ≤ W1 / W0 * |e3| + (W2 + |V0| / (((M : ℝ) + 3) * ((M : ℝ) + 4))) / W0 * |e2|
      + |V1| / (W0 * ((M : ℝ) + 3) * ((M : ℝ) + 4)) * |e1| + |V2| / (W0 * ((M : ℝ) + 3) * ((M : ℝ) + 4)) * |e0| := by
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set a := (m : ℝ) + 3
  set b := (m : ℝ) + 4
  set c := (M : ℝ) + 3
  set d := (M : ℝ) + 4
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have hd : 0 < d := by positivity
  have hca : c ≤ a := by simp only [a, c]; linarith
  have hdb : d ≤ b := by simp only [b, d]; linarith
  have hcd : c * d ≤ a * b := mul_le_mul hca hdb hd.le ha.le
  have hD : 0 < W0 * a * b := by positivity
  -- |e4| · D ≤ the absolute sum
  have key : |e4| * (W0 * a * b) ≤ W1 * a ^ 2 * |e3| + (W2 * ((m : ℝ) + 2) * a + |V0|) * |e2| + |V1| * |e1|
      + |V2| * |e0| := by
    rw [he, abs_div, abs_of_pos hD, div_mul_cancel₀ _ hD.ne', abs_neg]
    have t1 : |W1 * a ^ 2 * e3| = W1 * a ^ 2 * |e3| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hW1, abs_of_nonneg (sq_nonneg a)]
    have t2 : |(W2 * ((m : ℝ) + 2) * a + V0) * e2| ≤ (W2 * ((m : ℝ) + 2) * a + |V0|) * |e2| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |W2 * ((m : ℝ) + 2) * a + V0| ≤ |W2 * ((m : ℝ) + 2) * a| + |V0| := abs_add_le _ _
        _ = W2 * ((m : ℝ) + 2) * a + |V0| := by rw [abs_of_nonneg (by positivity)]
    have t3 : |V1 * e1| = |V1| * |e1| := abs_mul _ _
    have t4 : |V2 * e0| = |V2| * |e0| := abs_mul _ _
    calc |W1 * a ^ 2 * e3 + (W2 * ((m : ℝ) + 2) * a + V0) * e2 + V1 * e1 + V2 * e0|
        ≤ |W1 * a ^ 2 * e3| + |(W2 * ((m : ℝ) + 2) * a + V0) * e2| + |V1 * e1| + |V2 * e0| := by
          have := abs_add_le (W1 * a ^ 2 * e3 + (W2 * ((m : ℝ) + 2) * a + V0) * e2 + V1 * e1) (V2 * e0)
          have := abs_add_le (W1 * a ^ 2 * e3 + (W2 * ((m : ℝ) + 2) * a + V0) * e2) (V1 * e1)
          have := abs_add_le (W1 * a ^ 2 * e3) ((W2 * ((m : ℝ) + 2) * a + V0) * e2)
          linarith
      _ ≤ _ := by rw [t1, t3, t4]; linarith [t2]
  -- each coefficient times D dominates
  have s1 : W1 * a ^ 2 * |e3| ≤ W1 / W0 * |e3| * (W0 * a * b) := by
    rw [show W1 / W0 * |e3| * (W0 * a * b) = W1 * a * b * |e3| by field_simp]
    have : a ^ 2 ≤ a * b := by rw [sq]; exact mul_le_mul_of_nonneg_left (by simp only [a, b]; linarith) ha.le
    have := mul_le_mul_of_nonneg_left this hW1
    nlinarith [abs_nonneg e3]
  have s2 : (W2 * ((m : ℝ) + 2) * a + |V0|) * |e2| ≤
      (W2 + |V0| / (c * d)) / W0 * |e2| * (W0 * a * b) := by
    rw [show (W2 + |V0| / (c * d)) / W0 * |e2| * (W0 * a * b) = (W2 * (a * b) + |V0| * ((a * b) / (c * d))) * |e2| by
      field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : W2 * ((m : ℝ) + 2) * a ≤ W2 * (a * b) := by
      have : ((m : ℝ) + 2) * a ≤ a * b := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by simp only [b]; linarith) ha.le
      nlinarith
    have h2 : |V0| ≤ |V0| * ((a * b) / (c * d)) := by
      have : 1 ≤ (a * b) / (c * d) := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith [abs_nonneg V0]
    linarith
  have s3 : ∀ V e : ℝ, |V| * |e| ≤ |V| / (W0 * c * d) * |e| * (W0 * a * b) := by
    intro V e
    rw [show |V| / (W0 * c * d) * |e| * (W0 * a * b) = |V| * |e| * ((a * b) / (c * d)) by field_simp]
    have : 1 ≤ (a * b) / (c * d) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [mul_nonneg (abs_nonneg V) (abs_nonneg e)]
  have hfin : |e4| * (W0 * a * b) ≤ (W1 / W0 * |e3| + (W2 + |V0| / (c * d)) / W0 * |e2|
      + |V1| / (W0 * c * d) * |e1| + |V2| / (W0 * c * d) * |e0|) * (W0 * a * b) := by
    have := s3 V1 e1
    have := s3 V2 e0
    nlinarith
  have := le_of_mul_le_mul_right hfin hD
  simpa [c, d, mul_assoc] using this

theorem geom_shift (p : Prm) (hw0 : 0 < p.w0) (hw1 : 0 ≤ p.w1) (hw2 : 0 ≤ p.w2) (x y : ℝ) (M : ℕ) {q C : ℝ}
    (hq : 0 < q)
    (hchar : (gα p : ℝ) * q ^ 3 + (gβ p M : ℝ) * q ^ 2 + (gγ p M : ℝ) * q + (gδ p M : ℝ) ≤ q ^ 4)
    (hstart : ∀ j, j ≤ 3 → |ec p x y (j + M)| ≤ C * q ^ j) :
    ∀ n, |ec p x y (n + M)| ≤ C * q ^ n := by
  have hW0 : (0 : ℝ) < p.w0 := by exact_mod_cast hw0
  have hW1 : (0 : ℝ) ≤ p.w1 := by exact_mod_cast hw1
  have hW2 : (0 : ℝ) ≤ p.w2 := by exact_mod_cast hw2
  refine GeomBound.geom_bound (b := fun n => ec p x y (n + M)) (N := 0) hq ?_ ?_ ?_ ?_ (fun n _ => ?_) hchar
    (fun j hj => hstart j hj)
  · unfold gα; push_cast; positivity
  · unfold gβ; push_cast; positivity
  · unfold gγ; push_cast; positivity
  · unfold gδ; push_cast; positivity
  · have := rec_abs hW0 hW1 hW2 (M := M) (m := n + M) (by omega) (e4 := ec p x y (n + M + 4))
      (e3 := ec p x y (n + M + 3)) (e2 := ec p x y (n + M + 2)) (e1 := ec p x y (n + M + 1)) (e0 := ec p x y (n + M))
      (V0 := p.v0) (V1 := p.v1) (V2 := p.v2) (by rw [ec_succ4])
    simp only [gα, gβ, gγ, gδ]
    push_cast
    rw [show n + 4 + M = n + M + 4 by ring, show n + 3 + M = n + M + 3 by ring, show n + 2 + M = n + M + 2 by ring,
      show n + 1 + M = n + M + 1 by ring]
    exact this

/-! ## Tails -/

theorem tail0 {b : ℕ → ℝ} {C q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : ∀ n, |b n| ≤ C * q ^ n) :
    Summable b ∧ |∑' n, b n| ≤ C / (1 - q) := by
  have hg : HasSum (fun n : ℕ => C * q ^ n) (C / (1 - q)) := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left C
    simpa [div_eq_mul_inv] using this
  have hs : Summable b := Summable.of_norm_bounded hg.summable (fun n => by rw [Real.norm_eq_abs]; exact hb n)
  refine ⟨hs, ?_⟩
  calc |∑' n, b n| ≤ ∑' n, |b n| := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n, C * q ^ n := hs.abs.tsum_le_tsum hb hg.summable
    _ = C / (1 - q) := hg.tsum_eq

theorem tail1 {b : ℕ → ℝ} {C q : ℝ} (M : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : ∀ n, |b n| ≤ C * q ^ n) :
    Summable (fun n : ℕ => ((n : ℝ) + M + 1) * b (n + 1)) ∧
      |∑' n : ℕ, ((n : ℝ) + M + 1) * b (n + 1)| ≤ C * (q * M / (1 - q) + q / (1 - q) ^ 2) := by
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have h1 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ (n + 1)) (q / (1 - q) ^ 2) := by
    have h0 := hasSum_coe_mul_geometric_of_norm_lt_one hq
    have h1' := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) * q ^ n) 1).mpr h0
    convert h1' using 1
    simp
  have h2 : HasSum (fun n : ℕ => q ^ (n + 1)) (q / (1 - q)) := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
    convert this using 1
    · funext n; ring
    · field_simp
  have hT : HasSum (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) * q ^ (n + 1) + M * q ^ (n + 1)))
      (C * (q / (1 - q) ^ 2 + M * (q / (1 - q)))) := (h1.add (h2.mul_left (M : ℝ))).mul_left C
  have hbd : ∀ n : ℕ, |((n : ℝ) + M + 1) * b (n + 1)| ≤ C * (((n + 1 : ℕ) : ℝ) * q ^ (n + 1) + M * q ^ (n + 1)) := by
    intro n
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hb (n + 1)) (by positivity : (0 : ℝ) ≤ (n : ℝ) + M + 1)
    push_cast
    nlinarith
  have hs : Summable (fun n : ℕ => ((n : ℝ) + M + 1) * b (n + 1)) :=
    Summable.of_norm_bounded hT.summable (fun n => by rw [Real.norm_eq_abs]; exact hbd n)
  refine ⟨hs, ?_⟩
  calc |∑' n : ℕ, ((n : ℝ) + M + 1) * b (n + 1)| ≤ ∑' n : ℕ, |((n : ℝ) + M + 1) * b (n + 1)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ _ := hs.abs.tsum_le_tsum hbd hT.summable
    _ = C * (q / (1 - q) ^ 2 + M * (q / (1 - q))) := hT.tsum_eq
    _ = C * (q * M / (1 - q) + q / (1 - q) ^ 2) := by ring

/-- A bound past index M gives a bound on the whole sequence (constant not computed). -/
theorem geom_all {e : ℕ → ℝ} {C q : ℝ} {M : ℕ} (hq : 0 < q) (hb : ∀ n, |e (n + M)| ≤ C * q ^ n) :
    ∃ C', ∀ n, |e n| ≤ C' * q ^ n := by
  refine ⟨C / q ^ M + ∑ j ∈ Finset.range M, |e j| / q ^ j, fun n => ?_⟩
  have hS : 0 ≤ ∑ j ∈ Finset.range M, |e j| / q ^ j := Finset.sum_nonneg (fun j _ => by positivity)
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (by simpa using hb 0)
  by_cases hn : M ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + M := ⟨n - M, by omega⟩
    have h := hb m
    have : C * q ^ m = C / q ^ M * q ^ (m + M) := by
      rw [pow_add]; field_simp
    rw [this] at h
    have : C / q ^ M * q ^ (m + M) ≤ (C / q ^ M + ∑ j ∈ Finset.range M, |e j| / q ^ j) * q ^ (m + M) := by
      gcongr; linarith
    linarith
  · push Not at hn
    have hmem : n ∈ Finset.range M := Finset.mem_range.mpr hn
    have h1 : |e n| / q ^ n ≤ ∑ j ∈ Finset.range M, |e j| / q ^ j :=
      Finset.single_le_sum (f := fun j => |e j| / q ^ j) (fun j _ => by positivity) hmem
    have hqn : 0 < q ^ n := pow_pos hq n
    have : |e n| = |e n| / q ^ n * q ^ n := by field_simp
    rw [this]
    have : 0 ≤ C / q ^ M := by positivity
    gcongr
    linarith

/-! ## One column: enclosures of ∑ eₙ and ∑ (n + 1) eₙ₊₁ -/

/-- The magnitude bound of an interval. -/
def mag (I : Iv) : ℚ := max |I.lo| |I.hi|

theorem abs_le_mag {x : ℝ} {I : Iv} (hx : Iv.mem x I) : |x| ≤ (mag I : ℝ) := by
  unfold mag
  push_cast
  rw [abs_le]
  obtain ⟨h1, h2⟩ := hx
  constructor
  · have := neg_abs_le (I.lo : ℝ)
    have := le_max_left |(I.lo : ℝ)| |(I.hi : ℝ)|
    linarith
  · have := le_abs_self (I.hi : ℝ)
    have := le_max_right |(I.lo : ℝ)| |(I.hi : ℝ)|
    linarith

/-- The constant C of the bound past index M, from the four computed coefficients. -/
def cof (st : St4) (q : ℚ) : ℚ := max (max (mag st.e0) (mag st.e1 / q)) (max (mag st.e2 / q ^ 2) (mag st.e3 / q ^ 3))

def tailV (C q : ℚ) : ℚ := C / (1 - q)
def tailW (C q : ℚ) (M : ℕ) : ℚ := C * (q * M / (1 - q) + q / (1 - q) ^ 2)

/-- Enclosures of the value ∑ eₙ and the σ-derivative ∑ (n + 1)eₙ₊₁ at σ = 1. -/
def colV (p : Prm) (X Y : Iv) (M : ℕ) (q : ℚ) : Iv :=
  let st := trun p X Y M
  let t := tailV (cof st q) q
  iadd st.s0 ⟨-t, t⟩

def colW (p : Prm) (X Y : Iv) (M : ℕ) (q : ℚ) : Iv :=
  let st := trun p X Y M
  let t := tailW (cof st q) q M
  iadd st.s1 ⟨-t, t⟩

/-- The rational conditions of one column. -/
def colOK (p : Prm) (M : ℕ) (q : ℚ) : Prop :=
  0 < p.w0 ∧ 0 ≤ p.w1 ∧ 0 ≤ p.w2 ∧ 0 < q ∧ q < 1 ∧ gα p * q ^ 3 + gβ p M * q ^ 2 + gγ p M * q + gδ p M ≤ q ^ 4

theorem col_sound (p : Prm) {X Y : Iv} {x y : ℝ} (hx : Iv.mem x X) (hy : Iv.mem y Y) (M : ℕ) (q : ℚ)
    (hok : colOK p M q) :
    (∃ C', ∀ n, |ec p x y n| ≤ C' * (q : ℝ) ^ n) ∧ Summable (ec p x y) ∧ Summable (d1 (ec p x y)) ∧
      Iv.mem (∑' n, ec p x y n) (colV p X Y M q) ∧ Iv.mem (∑' n, d1 (ec p x y) n) (colW p X Y M q) := by
  obtain ⟨hw0, hw1, hw2, hq0, hq1, hchar⟩ := hok
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq1' : (q : ℝ) < 1 := by exact_mod_cast hq1
  set st := trun p X Y M with hst
  obtain ⟨i0, i1, i2, i3, is0, is1⟩ := trun_sound p hx hy M
  set C : ℚ := cof st q with hC
  have hstart : ∀ j, j ≤ 3 → |ec p x y (j + M)| ≤ (C : ℝ) * (q : ℝ) ^ j := by
    intro j hj
    have hmagC : ∀ (I : Iv) (j : ℕ), (mag I / q ^ j : ℚ) ≤ C → |ec p x y (j + M)| ≤ mag I →
        |ec p x y (j + M)| ≤ (C : ℝ) * (q : ℝ) ^ j := by
      intro I j hI he
      have hqj : (0 : ℚ) < q ^ j := pow_pos hq0 j
      have : mag I ≤ C * q ^ j := by rw [div_le_iff₀ hqj] at hI; exact hI
      have : ((mag I : ℚ) : ℝ) ≤ ((C * q ^ j : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    interval_cases j
    · refine hmagC st.e0 0 (by simp [hC, cof]) ?_
      simpa using abs_le_mag i0
    · refine hmagC st.e1 1 (by simp only [hC, cof, pow_one]; exact le_max_of_le_left (le_max_right _ _)) ?_
      rw [show 1 + M = M + 1 by ring]; exact abs_le_mag i1
    · refine hmagC st.e2 2 (by simp only [hC, cof]; exact le_max_of_le_right (le_max_left _ _)) ?_
      rw [show 2 + M = M + 2 by ring]; exact abs_le_mag i2
    · refine hmagC st.e3 3 (by simp only [hC, cof]; exact le_max_of_le_right (le_max_right _ _)) ?_
      rw [show 3 + M = M + 3 by ring]; exact abs_le_mag i3
  have hshift := geom_shift p hw0 hw1 hw2 x y M hq0' (by exact_mod_cast hchar) hstart
  obtain ⟨C', hC'⟩ := geom_all hq0' hshift
  have hsum : Summable (ec p x y) := (tail0 hq0'.le hq1' hC').1
  -- d1 is summable: its shift past M is (n + M + 1) e(n + M + 1)
  obtain ⟨hs1, ht1⟩ := tail1 (b := fun n => ec p x y (n + M)) M hq0'.le hq1' hshift
  have hd1shift : (fun n => d1 (ec p x y) (n + M)) = fun n : ℕ => ((n : ℝ) + M + 1) * ec p x y (n + 1 + M) := by
    funext n; simp only [d1]; push_cast; rw [show n + M + 1 = n + 1 + M by ring]
  have hsd : Summable (d1 (ec p x y)) := by
    rw [← summable_nat_add_iff M, hd1shift]
    exact hs1
  obtain ⟨hs0, ht0⟩ := tail0 hq0'.le hq1' hshift
  refine ⟨⟨C', hC'⟩, hsum, hsd, ?_, ?_⟩
  · rw [← hsum.sum_add_tsum_nat_add M]
    have hb : Iv.mem (∑' n, ec p x y (n + M)) ⟨-tailV C q, tailV C q⟩ := by
      unfold Iv.mem tailV
      push_cast
      exact abs_le.mp ht0
    exact mem_add is0 hb
  · rw [← hsd.sum_add_tsum_nat_add M, hd1shift]
    have hb : Iv.mem (∑' n : ℕ, ((n : ℝ) + M + 1) * ec p x y (n + 1 + M)) ⟨-tailW C q M, tailW C q M⟩ := by
      unfold Iv.mem tailW
      push_cast
      exact abs_le.mp ht1
    exact mem_add is1 hb

instance (p : Prm) (M : ℕ) (q : ℚ) : Decidable (colOK p M q) := by unfold colOK; infer_instance

/-! ## The step on a solution of the system -/

/-- Uniqueness for the regular system on [t₀, t₁] ⊆ [2, T]. -/
theorem unique_from {k A T t0 t1 : ℝ} (hk : |k| ≤ 3) (hA : |A| ≤ 3) (h2 : 2 ≤ t0) (hT : t1 ≤ T)
    {f g : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Icc (2 : ℝ) T, HasDerivWithinAt f (vf k A t (f t)) (Icc 2 T) t)
    (hg : ∀ t ∈ Icc t0 t1, HasDerivAt g (vf k A t (g t)) t) (he : f t0 = g t0) : EqOn f g (Icc t0 t1) := by
  refine ODE_solution_unique_of_mem_Icc_right (v := vf k A) (s := fun _ => univ)
    (K := Real.toNNReal (Checked.Quantum.RadialFlow.NB T))
    (fun t ht => (RadialGlobal.lip_vf hk hA ⟨h2.trans ht.1, ht.2.le.trans hT⟩).lipschitzOnWith)
    (fun t ht => ((hf t ⟨h2.trans ht.1, ht.2.trans hT⟩).continuousWithinAt).mono (Icc_subset_Icc h2 hT))
    (fun t ht => ?_) (fun _ _ => mem_univ _)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) (fun t ht => (hg t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun _ _ => mem_univ _) he
  exact (hf t ⟨h2.trans ht.1, ht.2.le.trans hT⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE (lt_of_lt_of_le ht.2 hT)) (Icc_subset_Icc_left (h2.trans ht.1)))

theorem tsum_zero_pow (b : ℕ → ℝ) : ∑' n, b n * (0 : ℝ) ^ n = b 0 := by
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

/-- **One step.** A solution of the regular system on [2, T] at ξ = t₀ + h is the combination of the two basis
columns with weights L(t₀) and h P(t₀)/(t₀² − 1). -/
theorem step_real {kq Aq t0 h : ℚ} {T : ℝ} (hk : |(kq : ℝ)| ≤ 3) (hA : |(Aq : ℝ)| ≤ 3) (h2 : (2 : ℝ) ≤ t0)
    (hh : (0 : ℝ) < h) (hT : (t0 : ℝ) + h ≤ T) {f : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Icc (2 : ℝ) T, HasDerivWithinAt f (vf kq Aq t (f t)) (Icc 2 T) t) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1)
    (hb1 : ∃ C, ∀ n, |ec (prm kq Aq t0 h) 1 0 n| ≤ C * q ^ n) (hb2 : ∃ C, ∀ n, |ec (prm kq Aq t0 h) 0 1 n| ≤ C * q ^ n)
    (hs1 : Summable (ec (prm kq Aq t0 h) 1 0)) (hs2 : Summable (ec (prm kq Aq t0 h) 0 1))
    (hd1 : Summable (d1 (ec (prm kq Aq t0 h) 1 0))) (hd2 : Summable (d1 (ec (prm kq Aq t0 h) 0 1))) :
    f ((t0 : ℝ) + h) = ((f t0).1 * ∑' n, ec (prm kq Aq t0 h) 1 0 n
        + (h : ℝ) * (f t0).2 / ((t0 : ℝ) ^ 2 - 1) * ∑' n, ec (prm kq Aq t0 h) 0 1 n,
      ((((t0 : ℝ) + h) ^ 2 - 1) / h) * ((f t0).1 * ∑' n, d1 (ec (prm kq Aq t0 h) 1 0) n
        + (h : ℝ) * (f t0).2 / ((t0 : ℝ) ^ 2 - 1) * ∑' n, d1 (ec (prm kq Aq t0 h) 0 1) n)) := by
  set p := prm kq Aq t0 h with hp
  set x := (f t0).1
  set y := (h : ℝ) * (f t0).2 / ((t0 : ℝ) ^ 2 - 1)
  set e := ec p x y with he
  have hD : (0 : ℝ) < (t0 : ℝ) ^ 2 - 1 := by nlinarith
  have hw0 : (p.w0 : ℝ) = (t0 : ℝ) ^ 2 - 1 := by simp [hp, prm]
  have hlin : ∀ n, e n = x * ec p 1 0 n + y * ec p 0 1 n := ec_lin p x y
  obtain ⟨C1, hC1⟩ := hb1
  obtain ⟨C2, hC2⟩ := hb2
  have hbe : ∀ n, |e n| ≤ (|x| * C1 + |y| * C2) * q ^ n := by
    intro n
    rw [hlin]
    calc |x * ec p 1 0 n + y * ec p 0 1 n| ≤ |x| * |ec p 1 0 n| + |y| * |ec p 0 1 n| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |x| * (C1 * q ^ n) + |y| * (C2 * q ^ n) := by gcongr; exact hC1 n; exact hC2 n
      _ = _ := by ring
  have hrec := ec_rec p (by rw [hw0]; exact hD.ne') x y
  set r := (1 + q⁻¹) / 2 with hr
  have hqi : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : 1 < r := by rw [hr]; linarith
  have hrq : r * q < 1 := by
    rw [hr]
    have : (1 + q⁻¹) / 2 * q = (q + 1) / 2 := by field_simp
    rw [this]; linarith
  set g : ℝ → ℝ := fun σ => ∑' n, e n * σ ^ n with hg
  set g1 : ℝ → ℝ := fun σ => ∑' n, d1 e n * σ ^ n with hg1
  set σf : ℝ → ℝ := fun t => (t - t0) / h with hσf
  set G : ℝ → ℝ × ℝ := fun t => (g (σf t),
    ((p.w0 : ℝ) + p.w1 * σf t + p.w2 * σf t ^ 2) * g1 (σf t) / h) with hG
  have hGd : ∀ t ∈ Icc (t0 : ℝ) (t0 + h), HasDerivAt G (vf kq Aq t (G t)) t := by
    intro t ht
    have hσ : σf t ∈ Ioo (-r) r := by
      have h0 : 0 ≤ σf t := div_nonneg (by linarith [ht.1]) hh.le
      have h1 : σf t ≤ 1 := by rw [hσf, div_le_one hh]; linarith [ht.2]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨d0, dP⟩ := flux_hasDerivAt hrec hbe hq0.le hr0 hrq hσ
    have hσd : HasDerivAt σf (1 / h) t := by
      have := ((hasDerivAt_id t).sub_const (t0 : ℝ)).div_const (h : ℝ)
      simpa [hσf] using this
    have c1 := d0.comp t hσd
    have c2 := (dP.comp t hσd).div_const (h : ℝ)
    have hc := c1.prodMk c2
    have ht2 : (t : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith [ht.1]
    have hw : (p.w0 : ℝ) + p.w1 * σf t + p.w2 * σf t ^ 2 = t ^ 2 - 1 := by
      simp only [hp, prm, hσf]; push_cast; field_simp; ring
    have hv : (p.v0 : ℝ) + p.v1 * σf t + p.v2 * σf t ^ 2 = (h : ℝ) ^ 2 * (4 * t - kq * t ^ 2 + Aq) := by
      simp only [hp, prm, hσf]; push_cast; field_simp; ring
    refine hc.congr_deriv ?_
    simp only [vf, hG, hg, hg1, he, hw, hv]
    ext
    · simp only
      field_simp
    · simp only
      field_simp
  have hG0 : G t0 = f t0 := by
    have hσ0 : σf t0 = 0 := by simp [hσf]
    simp only [hG, hσ0, hg, hg1, tsum_zero_pow]
    ext
    · simp [he, ec, x]
    · simp only [he, d1, ec]
      rw [hw0]
      simp only [y]
      field_simp
      simp
  have heq := unique_from hk hA h2 hT hf hGd hG0.symm
  rw [heq ⟨by linarith, le_rfl⟩]
  have hσ1 : σf ((t0 : ℝ) + h) = 1 := by simp only [hσf]; field_simp; ring
  have hsum : ∑' n, e n = x * ∑' n, ec p 1 0 n + y * ∑' n, ec p 0 1 n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left x).tsum_add (hs2.mul_left y)]
    exact tsum_congr hlin
  have hdsum : ∑' n, d1 e n = x * ∑' n, d1 (ec p 1 0) n + y * ∑' n, d1 (ec p 0 1) n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hd1.mul_left x).tsum_add (hd2.mul_left y)]
    refine tsum_congr (fun n => ?_)
    simp only [d1]
    rw [hlin]; ring
  simp only [hG, hσ1, hg, hg1, one_pow, mul_one, hsum, hdsum]
  ext
  · rfl
  · simp only [hp, prm]
    push_cast
    field_simp
    ring

/-! ## The step on boxes -/

/-- The box of the state at t₀ + h from a box of the state at t₀. -/
def boxStep (kq Aq t0 h : ℚ) (M : ℕ) (q : ℚ) (B : Iv × Iv) : Iv × Iv :=
  let p := prm kq Aq t0 h
  let Y := imul (pt (h / (t0 ^ 2 - 1))) B.2
  (rnd (iadd (imul B.1 (colV p (pt 1) (pt 0) M q)) (imul Y (colV p (pt 0) (pt 1) M q))),
    rnd (imul (pt (((t0 + h) ^ 2 - 1) / h))
      (iadd (imul B.1 (colW p (pt 1) (pt 0) M q)) (imul Y (colW p (pt 0) (pt 1) M q)))))

def stepOK (kq Aq t0 h : ℚ) (M : ℕ) (q : ℚ) : Prop := 2 ≤ t0 ∧ 0 < h ∧ colOK (prm kq Aq t0 h) M q

instance (kq Aq t0 h : ℚ) (M : ℕ) (q : ℚ) : Decidable (stepOK kq Aq t0 h M q) := by
  unfold stepOK; infer_instance

theorem boxStep_sound {kq Aq t0 h : ℚ} {M : ℕ} {q : ℚ} (hok : stepOK kq Aq t0 h M q) {T : ℝ}
    (hk : |(kq : ℝ)| ≤ 3) (hA : |(Aq : ℝ)| ≤ 3) (hT : (t0 : ℝ) + h ≤ T) {f : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Icc (2 : ℝ) T, HasDerivWithinAt f (vf kq Aq t (f t)) (Icc 2 T) t) {B : Iv × Iv}
    (hB1 : Iv.mem (f t0).1 B.1) (hB2 : Iv.mem (f t0).2 B.2) :
    Iv.mem (f ((t0 : ℝ) + h)).1 (boxStep kq Aq t0 h M q B).1 ∧
      Iv.mem (f ((t0 : ℝ) + h)).2 (boxStep kq Aq t0 h M q B).2 := by
  obtain ⟨h2, hh, hc⟩ := hok
  have m1 : Iv.mem (1 : ℝ) (pt 1) := by simp [Iv.mem, pt]
  have m0 : Iv.mem (0 : ℝ) (pt 0) := by simp [Iv.mem, pt]
  obtain ⟨hb1, hs1, hd1, hV1, hW1⟩ := col_sound (prm kq Aq t0 h) m1 m0 M q hc
  obtain ⟨hb2, hs2, hd2, hV2, hW2⟩ := col_sound (prm kq Aq t0 h) m0 m1 M q hc
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hc.2.2.2.1
  have hq1 : (q : ℝ) < 1 := by exact_mod_cast hc.2.2.2.2.1
  have h2' : (2 : ℝ) ≤ t0 := by exact_mod_cast h2
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hstep := step_real hk hA h2' hh' hT hf hq0 hq1 hb1 hb2 hs1 hs2 hd1 hd2
  rw [hstep]
  have hY : Iv.mem ((h : ℝ) * (f t0).2 / ((t0 : ℝ) ^ 2 - 1)) (imul (pt (h / (t0 ^ 2 - 1))) B.2) := by
    have := mem_mul (mem_pt' (h / (t0 ^ 2 - 1))) hB2
    convert this using 1
    push_cast; ring
  refine ⟨mem_rnd (mem_add (mem_mul hB1 hV1) (mem_mul hY hV2)), mem_rnd ?_⟩
  have := mem_mul (mem_pt' (((t0 + h) ^ 2 - 1) / h)) (mem_add (mem_mul hB1 hW1) (mem_mul hY hW2))
  convert this using 1
  push_cast; ring

/-- Inclusion of boxes. -/
def sub (I J : Iv) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem mem_of_sub {x : ℝ} {I J : Iv} (hx : Iv.mem x I) (h : sub I J) : Iv.mem x J := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (J.lo : ℝ) ≤ I.lo := by exact_mod_cast h1
  have h2' : (I.hi : ℝ) ≤ J.hi := by exact_mod_cast h2
  exact ⟨h1'.trans hx.1, hx.2.trans h2'⟩

/-- A step certified against a stated box B′. -/
def stepCheck (kq Aq t0 h : ℚ) (M : ℕ) (q : ℚ) (B B' : Iv × Iv) : Prop :=
  stepOK kq Aq t0 h M q ∧ sub (boxStep kq Aq t0 h M q B).1 B'.1 ∧ sub (boxStep kq Aq t0 h M q B).2 B'.2

instance (kq Aq t0 h : ℚ) (M : ℕ) (q : ℚ) (B B' : Iv × Iv) : Decidable (stepCheck kq Aq t0 h M q B B') := by
  unfold stepCheck sub; infer_instance

theorem stepCheck_sound {kq Aq t0 h : ℚ} {M : ℕ} {q : ℚ} {B B' : Iv × Iv} (hc : stepCheck kq Aq t0 h M q B B')
    {T : ℝ} (hk : |(kq : ℝ)| ≤ 3) (hA : |(Aq : ℝ)| ≤ 3) (hT : (t0 : ℝ) + h ≤ T) {f : ℝ → ℝ × ℝ}
    (hf : ∀ t ∈ Icc (2 : ℝ) T, HasDerivWithinAt f (vf kq Aq t (f t)) (Icc 2 T) t)
    (hB1 : Iv.mem (f t0).1 B.1) (hB2 : Iv.mem (f t0).2 B.2) :
    Iv.mem (f ((t0 : ℝ) + h)).1 B'.1 ∧ Iv.mem (f ((t0 : ℝ) + h)).2 B'.2 := by
  obtain ⟨hok, s1, s2⟩ := hc
  obtain ⟨m1, m2⟩ := boxStep_sound hok hk hA hT hf hB1 hB2
  exact ⟨mem_of_sub m1 s1, mem_of_sub m2 s2⟩

/-! ## The Frobenius state at ξ = 2 -/

/-- The recurrence of `FrobParam.fc` at u = 1 with the partial sums of RL and of RL′ (`gs`). -/
def stepD (kq : ℚ) (AI : Iv) (n : ℕ) (st : St) : St :=
  let t : Iv := ⟨-(((n : ℚ) + 2) * ((n : ℚ) + 3) + (4 - kq + AI.hi)),
    -(((n : ℚ) + 2) * ((n : ℚ) + 3) + (4 - kq + AI.lo))⟩
  let num := iadd (iadd (imul t st.b2) (imul ⟨-(4 - 2 * kq), -(4 - 2 * kq)⟩ st.b1)) (imul ⟨kq, kq⟩ st.b0)
  ⟨st.b1, st.b2, rnd (ismul (1 / (2 * ((n : ℚ) + 3) ^ 2)) num), rnd (iadd st.gs (ismul ((n : ℚ) + 1) st.b1)),
    rnd (iadd st.ms st.b0), st.pw⟩

def runD (kq : ℚ) (AI : Iv) : ℕ → St
  | 0 => startF kq AI
  | n + 1 => stepD kq AI n (runD kq AI n)

def InvD (k A : ℝ) (n : ℕ) (st : St) : Prop :=
  Iv.mem (cf k A n) st.b0 ∧ Iv.mem (cf k A (n + 1)) st.b1 ∧ Iv.mem (cf k A (n + 2)) st.b2 ∧
    Iv.mem (∑ j ∈ Finset.range n, cf k A j) st.ms ∧ Iv.mem (∑ j ∈ Finset.range n, d1 (cf k A) j) st.gs

theorem runD_sound (kq : ℚ) (AI : Iv) {A : ℝ} (hA : Iv.mem A AI) : ∀ n, InvD kq A n (runD kq AI n) := by
  have h0 := runF_sound kq AI (U := ⟨1, 1⟩) (u := 1) hA (by simp [Iv.mem]) 0
  intro n
  induction n with
  | zero =>
    obtain ⟨i0, i1, i2, -, -⟩ := h0
    refine ⟨i0, i1, i2, ?_, ?_⟩
    · simp [Iv.mem, runD, startF]
    · simp [Iv.mem, runD, startF]
  | succ n ih =>
    obtain ⟨i0, i1, i2, im, ig⟩ := ih
    refine ⟨i1, i2, ?_, ?_, ?_⟩
    · have ht : Iv.mem (-(((n : ℝ) + 2) * ((n : ℝ) + 3) + (4 - kq + A)))
          ⟨-(((n : ℚ) + 2) * ((n : ℚ) + 3) + (4 - kq + AI.hi)), -(((n : ℚ) + 2) * ((n : ℚ) + 3) + (4 - kq + AI.lo))⟩ := by
        unfold Iv.mem at *; push_cast; constructor <;> linarith [hA.1, hA.2]
      have hnum := mem_add (mem_add (mem_mul ht i2) (mem_mul (mem_pt (-(4 - 2 * kq))) i1)) (mem_mul (mem_pt kq) i0)
      have hpos : (0 : ℚ) ≤ 1 / (2 * ((n : ℚ) + 3) ^ 2) := by positivity
      have := mem_rnd (mem_smul hpos hnum)
      simp only [runD, stepD]
      convert this using 1
      rw [show n + 1 + 2 = n + 3 by ring]
      simp only [cf]
      rw [FrobParam.fc_succ3]
      push_cast; ring
    · have := mem_rnd (mem_add im i0)
      simp only [runD, stepD]
      convert this using 1
      simp only [Finset.sum_range_succ]
    · have hpos : (0 : ℚ) ≤ (n : ℚ) + 1 := by positivity
      have := mem_rnd (mem_add ig (mem_smul hpos i1))
      simp only [runD, stepD]
      convert this using 1
      simp only [Finset.sum_range_succ, d1]
      push_cast; ring

/-- The tail constant 12¹⁹ (2/3)ᴺ. -/
def frobC (N : ℕ) : ℚ := 12 ^ 19 * (2 / 3) ^ N

/-- The box of (L(2), P(2)) = (RL(1), 3 RL′(1)). -/
def frobBox (kq Aq : ℚ) (N : ℕ) : Iv × Iv :=
  let st := runD kq ⟨Aq, Aq⟩ N
  (iadd st.ms ⟨-(3 * frobC N), 3 * frobC N⟩,
    ismul 3 (iadd st.gs ⟨-(frobC N * (2 * N + 6)), frobC N * (2 * N + 6)⟩))

theorem frobBox_sound {kq Aq : ℚ} (hk : (kq : ℝ) ∈ Icc (0 : ℝ) 3) (hA : (Aq : ℝ) ∈ Icc (0 : ℝ) 3) (N : ℕ) :
    Iv.mem (RL kq Aq 1) (frobBox kq Aq N).1 ∧ Iv.mem (3 * RLd kq Aq 1) (frobBox kq Aq N).2 := by
  obtain ⟨-, -, -, im, ig⟩ := runD_sound kq ⟨Aq, Aq⟩ (A := Aq) ⟨le_rfl, le_rfl⟩ N
  have hs := Checked.Quantum.RadialStart.small_of hk hA
  have hgeom := FrobParam.fc_geom hs
  have hshift : ∀ n, |cf kq Aq (n + N)| ≤ (frobC N : ℝ) * (2 / 3 : ℝ) ^ n := by
    intro n
    have := hgeom (n + N)
    unfold frobC; push_cast
    rw [pow_add] at this
    unfold FrobParam.CF at this
    simp only [cf]
    linarith [show (12 : ℝ) ^ 19 * ((2 / 3) ^ n * (2 / 3) ^ N) = 12 ^ 19 * (2 / 3) ^ N * (2 / 3) ^ n by ring]
  obtain ⟨hs0, ht0⟩ := tail0 (by norm_num) (by norm_num) hshift
  obtain ⟨hs1, ht1⟩ := tail1 (b := fun n => cf kq Aq (n + N)) N (by norm_num) (by norm_num) hshift
  have hsum : Summable (cf kq Aq) := (summable_nat_add_iff N).mp hs0
  have hd1shift : (fun n => d1 (cf kq Aq) (n + N)) = fun n : ℕ => ((n : ℝ) + N + 1) * cf kq Aq (n + 1 + N) := by
    funext n; simp only [d1]; push_cast; rw [show n + N + 1 = n + 1 + N by ring]
  have hsd : Summable (d1 (cf kq Aq)) := by
    rw [← summable_nat_add_iff N, hd1shift]; exact hs1
  have hRL : RL kq Aq 1 = ∑' n, cf kq Aq n := by
    simp [RL, FrobParam.sol, cf]
  have hRLd : RLd kq Aq 1 = ∑' n, d1 (cf kq Aq) n := by
    simp [RLd, FrobParam.dsol, cf]
  constructor
  · rw [hRL, ← hsum.sum_add_tsum_nat_add N]
    refine mem_add im ?_
    unfold Iv.mem; push_cast
    have e0 : (frobC N : ℝ) / (1 - 2 / 3) = 3 * frobC N := by ring
    rw [e0] at ht0
    have := abs_le.mp ht0
    constructor <;> linarith [this.1, this.2]
  · rw [hRLd, ← hsd.sum_add_tsum_nat_add N, hd1shift]
    have hb : Iv.mem (∑' n : ℕ, ((n : ℝ) + N + 1) * cf kq Aq (n + 1 + N))
        ⟨-(frobC N * (2 * N + 6)), frobC N * (2 * N + 6)⟩ := by
      unfold Iv.mem; push_cast
      have := abs_le.mp ht1
      have e : (frobC N : ℝ) * (2 / 3 * N / (1 - 2 / 3) + 2 / 3 / (1 - 2 / 3) ^ 2) = frobC N * (2 * N + 6) := by ring
      rw [e] at this
      constructor <;> linarith [this.1, this.2]
    exact mem_smul (by norm_num) (mem_add ig hb)

end Checked.Quantum.RadialSteps
