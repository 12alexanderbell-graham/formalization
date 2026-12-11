import Readings.Lat4B

/-!
# Referee check: the hypotheses of reader B's Theorem 1.2 / 1.3 are jointly satisfiable

We exhibit an explicit witness
`c = 9, n = 3, k = 1, m = 1, p = 8192, q = 8, α² = 1/4, B = 1, d = 1`
and a stateless oracle that accepts exactly the one word
`encSamples 1 3 0 0` (the sample word with zero `a`-vector and zero `b`),
and prove in Lean that every hypothesis of `ReaderLat4B.reading_thm_1_2`
(identical to those of `reading_thm_1_3`) holds.

The nontrivial part is the LWE advantage: for this oracle
`lweExp = errWeight 8 4 0 / 512` and `uniExp = 1/4096`, so the advantage is
`errWeight 8 4 0 / 512 - 1 / 4096 ≥ (3/16)/512 - 1/4096 = 1/8192 = 1/p`,
using the certified lower bound `errWeight 8 4 0 ≥ 3/16`
(from `∫_{-1/2}^{1/2} exp(-π x²/16)/4 dx ≥ 3/16`, via `exp(-y) ≥ 1 - y`).
-/

set_option maxHeartbeats 1000000

namespace Machine4
namespace NonVacB

open ReaderLat4B

/-! ## Part 1: the all-zero sample word is hit only by the all-zero sample -/

lemma rev_bits_cons : ∀ n : ℕ, n ≠ 0 → ∃ l, (Nat.bits n).reverse = true :: l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      have hk0 : k ≠ 0 := by omega
      have hn2 : n = 2 * k := by omega
      obtain ⟨l, hl⟩ := ih k (by omega) hk0
      refine ⟨l ++ [false], ?_⟩
      rw [hn2, Nat.bit0_bits k hk0, List.reverse_cons, hl]
      simp
    · obtain ⟨k, hk⟩ := ho
      rcases Nat.eq_zero_or_pos k with hk0 | hpos
      · refine ⟨[], ?_⟩
        rw [hk, hk0]
        norm_num [Nat.one_bits]
      · obtain ⟨l, hl⟩ := ih k (by omega) (by omega)
        refine ⟨l ++ [true], ?_⟩
        rw [hk, Nat.bit1_bits k, List.reverse_cons, hl]
        simp

lemma encNat_zero : encNat 0 = [Sym.zero] := by simp [encNat]

lemma encNat_cons (x : ℕ) (hx : x ≠ 0) : ∃ l, encNat x = Sym.one :: l := by
  obtain ⟨l, hl⟩ := rev_bits_cons x hx
  exact ⟨l.map (fun b => if b then Sym.one else Sym.zero), by simp [encNat, hx, hl]⟩

/-- A list starting with `zero` whose head block is `encNat x` forces `x = 0`. -/
lemma step {x : ℕ} {l1 l2 : List Sym} (h : encNat x ++ l1 = Sym.zero :: l2) :
    x = 0 ∧ l1 = l2 := by
  by_cases hx : x = 0
  · subst hx
    rw [encNat_zero] at h
    simp at h
    exact ⟨rfl, h⟩
  · exfalso
    obtain ⟨l, hl⟩ := encNat_cons x hx
    rw [hl] at h
    simp at h

/-- The word accepted by our oracle. -/
def tgtW : List Sym :=
  [Sym.zero, Sym.sep, Sym.zero, Sym.sep, Sym.zero, Sym.sep, Sym.zero, Sym.sep]

lemma steps {x1 x2 x3 x4 : ℕ}
    (h : encNatS x1 ++ (encNatS x2 ++ (encNatS x3 ++ encNatS x4)) = tgtW) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  simp only [encNatS, tgtW, List.append_assoc, List.singleton_append, List.cons_append,
    List.nil_append] at h
  obtain ⟨e1, h⟩ := step h
  rw [List.cons.injEq] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨e2, h⟩ := step h
  rw [List.cons.injEq] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨e3, h⟩ := step h
  rw [List.cons.injEq] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨e4, -⟩ := step h
  exact ⟨e1, e2, e3, e4⟩

lemma encSamples_expand (A : Fin 1 → Fin 3 → ℕ) (b : Fin 1 → ℕ) :
    encSamples 1 3 A b =
      encNatS (A 0 0) ++ (encNatS (A 0 1) ++ (encNatS (A 0 2) ++ encNatS (b 0))) := by
  have h1 : List.finRange 1 = [0] := by first | rfl | decide
  have h3 : List.finRange 3 = [(0 : Fin 3), 1, 2] := by first | rfl | decide
  simp [encSamples, h1, h3]

lemma encSamples_eq_tgt (A : Fin 1 → Fin 3 → ℕ) (b : Fin 1 → ℕ) :
    encSamples 1 3 A b = tgtW ↔ (A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 0 2 = 0 ∧ b 0 = 0) := by
  rw [encSamples_expand]
  refine ⟨steps, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  simp [encNatS, encNat_zero, tgtW]

/-! ## Part 2: the oracle, and the two expectations -/

noncomputable def acc0 : List Sym → ℝ := fun w => if w = tgtW then 1 else 0

lemma acc0_nonneg (w : List Sym) : 0 ≤ acc0 w := by
  unfold acc0; split <;> norm_num

lemma acc0_le_one (w : List Sym) : acc0 w ≤ 1 := by
  unfold acc0; split <;> norm_num

noncomputable def O0 : StatelessOracle := ⟨acc0, acc0_nonneg, acc0_le_one⟩

lemma acc0_apply (A : Fin 1 → Fin 3 → ℕ) (b : Fin 1 → ℕ) :
    acc0 (encSamples 1 3 A b) =
      if A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 0 2 = 0 ∧ b 0 = 0 then 1 else 0 := by
  unfold acc0
  exact if_congr (encSamples_eq_tgt A b) rfl rfl

lemma fin8_eq_zero {x : Fin 8} (h : (x : ℕ) = 0) : x = 0 := Fin.ext (by simpa using h)

lemma A_eq_zero {A : Fin 1 → Fin 3 → Fin 8} (h0 : ((A 0 0 : ℕ)) = 0) (h1 : ((A 0 1 : ℕ)) = 0)
    (h2 : ((A 0 2 : ℕ)) = 0) : A = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first
      | simpa using fin8_eq_zero h0
      | simpa using fin8_eq_zero h1
      | simpa using fin8_eq_zero h2

lemma e_eq_zero {e : Fin 1 → Fin 8} (h : ((e 0 : ℕ)) = 0) : e = 0 := by
  funext i
  fin_cases i
  simpa using fin8_eq_zero h

lemma acc0_apply' (A : Fin 1 → Fin 3 → Fin 8) (b : Fin 1 → ℕ) :
    acc0 (encSamples 1 3 (fun i j => ((A i j : ℕ))) b) =
      if A = 0 ∧ b 0 = 0 then 1 else 0 := by
  rw [acc0_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨A_eq_zero h0 h1 h2, h3⟩
  · rintro ⟨rfl, h3⟩
    refine ⟨?_, ?_, ?_, h3⟩ <;> simp

lemma uni_val : uniExp 3 1 8 acc0 = 1 / 4096 := by
  have key : ∀ (A : Fin 1 → Fin 3 → Fin 8) (b : Fin 1 → Fin 8),
      acc0 (encSamples 1 3 (fun i j => ((A i j : ℕ))) (fun i => ((b i : ℕ)))) =
        if A = 0 ∧ b = 0 then (1 : ℝ) else 0 := by
    intro A b
    rw [acc0_apply' A (fun i => ((b i : ℕ)))]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨h1, h2⟩
      exact ⟨h1, e_eq_zero h2⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, by simp⟩
  have hsum : (∑ A : Fin 1 → Fin 3 → Fin 8, ∑ b : Fin 1 → Fin 8,
      (if A = 0 ∧ b = 0 then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single_of_mem (0 : Fin 1 → Fin 3 → Fin 8) (Finset.mem_univ _)
      (fun A _ hA => Finset.sum_eq_zero (fun b _ => by simp [hA]))]
    simp
  unfold uniExp
  simp only [key]
  rw [hsum]
  norm_num

lemma lwe_val : lweExp 3 1 8 4 acc0 = errWeight 8 4 0 / 512 := by
  have key : ∀ (sec : Fin 3 → Fin 8) (A : Fin 1 → Fin 3 → Fin 8) (e : Fin 1 → Fin 8),
      (∏ i, errWeight 8 4 ((e i : ℕ))) *
          acc0 (encSamples 1 3 (fun i j => ((A i j : ℕ)))
            (fun i => ((∑ j, ((A i j : ℕ)) * ((sec j : ℕ))) + ((e i : ℕ))) % 8)) =
        if A = 0 ∧ e = 0 then errWeight 8 4 0 else 0 := by
    intro sec A e
    rw [acc0_apply' A]
    by_cases hA : A = 0
    · subst hA
      have hlt : ((e 0 : ℕ)) < 8 := (e 0).isLt
      have hb : ((∑ j, (((0 : Fin 1 → Fin 3 → Fin 8) 0 j : ℕ)) * ((sec j : ℕ)))
          + ((e 0 : ℕ))) % 8 = ((e 0 : ℕ)) := by
        simp [Nat.mod_eq_of_lt hlt]
      rw [hb]
      by_cases he : e = 0
      · subst he
        simp
      · have he0 : ((e 0 : ℕ)) ≠ 0 := fun h => he (e_eq_zero h)
        simp [he, he0]
    · simp [hA]
  have hsum : (∑ A : Fin 1 → Fin 3 → Fin 8, ∑ e : Fin 1 → Fin 8,
      (if A = 0 ∧ e = 0 then errWeight 8 4 0 else 0)) = errWeight 8 4 0 := by
    rw [Finset.sum_eq_single_of_mem (0 : Fin 1 → Fin 3 → Fin 8) (Finset.mem_univ _)
      (fun A _ hA => Finset.sum_eq_zero (fun e _ => by simp [hA]))]
    simp
  have hc : (Fintype.card (Fin 3 → Fin 8)) = 512 := by simp
  unfold lweExp
  simp only [key]
  rw [hsum, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  push_cast
  ring

/-! ## Part 3: a certified lower bound on the error weight -/

lemma gaussRound4_nonneg (j : ℤ) : 0 ≤ gaussRound 4 j := by
  unfold gaussRound
  refine intervalIntegral.integral_nonneg (by linarith) ?_
  intro u _
  positivity

lemma gaussRound4_le (j : ℤ) (C : ℝ)
    (hC : ∀ x : ℝ, (j : ℝ) - 1 / 2 ≤ x → x ≤ (j : ℝ) + 1 / 2 →
      Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) / 4 ≤ C) :
    gaussRound 4 j ≤ C := by
  have hab : (j : ℝ) - 1 / 2 ≤ (j : ℝ) + 1 / 2 := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) / 4)
    (a := (j : ℝ) - 1 / 2) (b := (j : ℝ) + 1 / 2) (C := C) ?_
  · unfold gaussRound
    calc (∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2),
            Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) / 4)
        ≤ ‖∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2),
            Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) / 4‖ := Real.le_norm_self _
      _ ≤ C * |((j : ℝ) + 1 / 2) - ((j : ℝ) - 1 / 2)| := h
      _ = C := by norm_num
  · intro x hx
    rw [Set.uIoc_of_le hab] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hC x (le_of_lt hx.1) hx.2

lemma gauss_bound (n : ℕ) (j : ℤ) (hj : 8 * (n : ℝ) ≤ |(j : ℝ)|) :
    gaussRound 4 j ≤ (1 / 4) * Real.exp (-(n : ℝ)) := by
  refine gaussRound4_le j _ ?_
  intro x hx1 hx2
  have hπ : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have habs : |(j : ℝ)| - 1 / 2 ≤ |x| := by
    have h1 : |(j : ℝ)| - |x| ≤ |(j : ℝ) - x| := abs_sub_abs_le_abs_sub _ _
    have h2 : |(j : ℝ) - x| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hkey : (n : ℝ) ≤ Real.pi * x ^ 2 / 16 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]
      simp only [Nat.cast_zero]
      positivity
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
      have h7 : 7 * (n : ℝ) ≤ |x| := by linarith
      have h49 : 49 * (n : ℝ) ≤ x ^ 2 := by
        nlinarith [h7, sq_abs x, abs_nonneg x, hn1, hn0]
      have hp : (0 : ℝ) ≤ (Real.pi - 3) * x ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg x)
      nlinarith [hp, h49, hn0]
  have hexp : Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) ≤ Real.exp (-(n : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have h16 : -Real.pi * x ^ 2 / (4 : ℝ) ^ 2 = -(Real.pi * x ^ 2 / 16) := by ring
    rw [h16]
    linarith
  linarith

lemma summable_gauss :
    Summable (fun t : ℤ => gaussRound 4 (((0 : ℕ) : ℤ) + t * ((8 : ℕ) : ℤ))) := by
  have hmaj : Summable (fun n : ℕ => (1 / 4 : ℝ) * Real.exp (-(n : ℝ))) :=
    Real.summable_exp_neg_nat.mul_left _
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => gaussRound4_nonneg _) (fun n => ?_) hmaj
    refine gauss_bound n _ ?_
    have : |((((0 : ℕ) : ℤ) + (n : ℤ) * ((8 : ℕ) : ℤ) : ℤ) : ℝ)| = 8 * (n : ℝ) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [this]
  · refine Summable.of_nonneg_of_le (fun n => gaussRound4_nonneg _) (fun n => ?_) hmaj
    refine gauss_bound n _ ?_
    have : |((((0 : ℕ) : ℤ) + (-(n : ℤ)) * ((8 : ℕ) : ℤ) : ℤ) : ℝ)| = 8 * (n : ℝ) := by
      push_cast
      rw [abs_of_nonpos (by have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)]
      ring
    rw [this]

lemma gauss0_lb : (3 : ℝ) / 16 ≤ gaussRound 4 0 := by
  unfold gaussRound
  have hcont : Continuous (fun x : ℝ => Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) / 4) := by
    fun_prop
  have hab : (((0 : ℤ) : ℝ) - 1 / 2) ≤ (((0 : ℤ) : ℝ) + 1 / 2) := by norm_num
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (f := fun _ : ℝ => (3 : ℝ) / 16)
    (g := fun x : ℝ => Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) / 4)
    hab intervalIntegrable_const (hcont.intervalIntegrable _ _) ?_
  · calc (3 : ℝ) / 16 = ∫ _ in (((0 : ℤ) : ℝ) - 1 / 2)..(((0 : ℤ) : ℝ) + 1 / 2), (3 : ℝ) / 16 := by
          rw [intervalIntegral.integral_const]; norm_num
      _ ≤ _ := hmono
  · intro x hx
    rw [Set.mem_Icc] at hx
    have hx2 : x ^ 2 ≤ 1 / 4 := by
      nlinarith [hx.1, hx.2]
    have hπ : Real.pi ≤ 4 := Real.pi_le_four
    have hy : -Real.pi * x ^ 2 / (4 : ℝ) ^ 2 = -(Real.pi * x ^ 2 / 16) := by ring
    have hle : (3 : ℝ) / 4 ≤ Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) := by
      rw [hy]
      have h1 : -(Real.pi * x ^ 2 / 16) + 1 ≤ Real.exp (-(Real.pi * x ^ 2 / 16)) :=
        Real.add_one_le_exp _
      have h2 : Real.pi * x ^ 2 / 16 ≤ 1 / 16 := by
        nlinarith [sq_nonneg x, Real.pi_pos]
      linarith
    show (3 : ℝ) / 16 ≤ Real.exp (-Real.pi * x ^ 2 / (4 : ℝ) ^ 2) / 4
    linarith

lemma errWeight_lb : (3 : ℝ) / 16 ≤ errWeight 8 4 0 := by
  have h0 : gaussRound 4 (((0 : ℕ) : ℤ) + (0 : ℤ) * ((8 : ℕ) : ℤ)) = gaussRound 4 0 := by
    norm_num
  calc (3 : ℝ) / 16 ≤ gaussRound 4 (((0 : ℕ) : ℤ) + (0 : ℤ) * ((8 : ℕ) : ℤ)) := by
        rw [h0]; exact gauss0_lb
    _ ≤ errWeight 8 4 0 :=
        summable_gauss.le_tsum 0 (fun j _ => gaussRound4_nonneg _)

/-! ## Part 4: the advantage, and the witness -/

lemma adv_lb : 1 / (8192 : ℝ) ≤ lweAdvantage acc0 3 1 8 (1 / 2) := by
  unfold lweAdvantage
  have h8 : (1 / 2 : ℝ) * ((8 : ℕ) : ℝ) = 4 := by norm_num
  rw [h8, lwe_val, uni_val]
  have hW := errWeight_lb
  calc 1 / (8192 : ℝ) ≤ errWeight 8 4 0 / 512 - 1 / 4096 := by linarith
    _ ≤ |errWeight 8 4 0 / 512 - 1 / 4096| := le_abs_self _

theorem hyps_satisfiable :
    ∃ (c : ℝ) (n k m p q : ℕ) (α2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ)
      (O : ReaderLat4B.StatelessOracle),
      1 ≤ c ∧ 3 ≤ n ∧ 2 ≤ q ∧ 1 ≤ k ∧ 1 ≤ m ∧ 1 ≤ p ∧ 0 < α2 ∧ α2 < 1 ∧
      (k : ℝ) ≤ (n : ℝ) ^ c ∧ (m : ℝ) ≤ (n : ℝ) ^ c ∧ (p : ℝ) ≤ (n : ℝ) ^ c ∧
      1 / Real.sqrt (α2 : ℝ) ≤ (n : ℝ) ^ c ∧
      (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.sqrt (α2 : ℝ) * q ∧ B.det ≠ 0 ∧ 0 < d ∧
      1 / (p : ℝ) ≤ ReaderLat4B.lweAdvantage O.acc (k * n) m q (Real.sqrt (α2 : ℝ)) := by
  have hsqrt : Real.sqrt (((1 / 4 : ℚ) : ℝ)) = 1 / 2 := by
    rw [show (((1 / 4 : ℚ)) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : (((3 : ℕ) : ℝ)) ^ (9 : ℝ) = 19683 := by
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨9, 3, 1, 1, 8192, 8, 1 / 4, 1, 1, O0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_,
    by simp, by norm_num, ?_⟩
  · rw [h3]; norm_num
  · rw [h3]; norm_num
  · rw [h3]; norm_num
  · rw [hsqrt, h3]; norm_num
  · rw [hsqrt]
    have : (2 : ℝ) ^ ((3 : ℕ) : ℝ) / 2 ≤ 4 := by
      norm_num
    calc (2 : ℝ) ^ ((((3 : ℕ) : ℝ)) / 2) ≤ (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_left_iff (by norm_num) |>.mpr ?_
          norm_num
      _ = 4 := by rw [Real.rpow_natCast]; norm_num
      _ = 1 / 2 * ((8 : ℕ) : ℝ) := by norm_num
  · rw [hsqrt]
    show 1 / ((8192 : ℕ) : ℝ) ≤ lweAdvantage acc0 (1 * 3) 1 8 (1 / 2)
    norm_num
    exact adv_lb

end NonVacB
end Machine4

#print axioms Machine4.NonVacB.hyps_satisfiable
