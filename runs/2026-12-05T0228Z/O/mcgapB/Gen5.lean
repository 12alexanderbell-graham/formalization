import Closure.MCBGen4

/-!
# O155 reader B, `reading_maxcut_gap`: the generator is a polynomial-time TM2 computation (run 2026-12-05T0228Z)

* `MCB.genComp : Turing.TM2ComputableInPolyTime MCB.Raw.enc id MCB.Raw.out`, time `200 (|w| + 1)²`;
* `MCB.genComp_fin`: every stack alphabet is `Bool`;
* `MCB.out_length_le`: `|Raw.out r| ≤ 200 (|Raw.enc r| + 1)²` (for `TM2ComputableInPolyTime.compOfBound`).
-/

open StackMachine UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MCB

theorem enc_length (r : Raw) : r.enc.length = (2 * r.n.bits.length + 1) + (2 * r.s.bits.length + 1) + r.n * r.n := by
  simp [Raw.enc, frm_length, r.len]; omega

theorem out_length_raw (r : Raw) : r.out.length ≤
    2 * (r.n + Pv r.s r.tbl) + 2 + r.n * (r.n * (2 * Mv r.s r.tbl + 6) + 6 * Pv r.s r.tbl) +
      Pv r.s r.tbl * (2 * Mv r.s r.tbl + 6 + 6 * Pv r.s r.tbl) := by
  simp only [Raw.out, stream_eq r.n r.s r.tbl r.len, List.length_append, tk_length]
  have := rowsF_length r.n (Mv r.s r.tbl) (Pv r.s r.tbl) r.n 0 r.tbl
  have := padF_length (Mv r.s r.tbl) (Pv r.s r.tbl)
  omega

/-- The size facts on a typed word: every count is at most the word length `L`. -/
theorem sizes (r : Raw) : r.n.bits.length ≤ r.enc.length ∧ r.s.bits.length ≤ r.enc.length ∧
    r.n * r.n ≤ r.enc.length ∧ r.n ≤ r.enc.length ∧ r.s ≤ r.enc.length ∧ ecnt r.tbl ≤ r.enc.length ∧
    Mv r.s r.tbl ≤ r.enc.length ∧ Pv r.s r.tbl ≤ r.enc.length := by
  have hL := enc_length r
  have hnn : r.n ≤ r.n * r.n := Nat.le_mul_self _
  have hE : ecnt r.tbl ≤ r.n * r.n := by
    have := List.count_le_length (a := true) (l := r.tbl); rw [r.len] at this; simp only [ecnt]; omega
  have hs := r.small
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · simp only [Mv]; omega
  · simp only [Pv, Mv]; omega

theorem poly_bound (nb sb n s E M P O L : ℕ) (h1 : nb ≤ L) (h2 : sb ≤ L) (h3 : n * n ≤ L) (h4 : n ≤ L)
    (h5 : s ≤ L) (h6 : E ≤ L) (h7 : M ≤ L) (h8 : P ≤ L)
    (hO : O ≤ 2 * (n + P) + 2 + n * (n * (2 * M + 6) + 6 * P) + P * (2 * M + 6 + 6 * P)) :
    Tb nb sb n s E M P O ≤ 200 * (L + 1) ^ 2 := by
  have a1 : nb * (3 * n + 5) ≤ (L + 1) * (5 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : sb * (3 * s + 5) ≤ (L + 1) * (5 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : n * n * (2 * M + 6) ≤ (L + 1) * (6 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a4 : n * (2 * n + 2 * P + 7) ≤ (L + 1) * (7 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a5 : P * (2 * M + 2 * P + 6) ≤ (L + 1) * (6 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a6 : n * (6 * P) ≤ (L + 1) * (6 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a7 : P * (2 * M + 6 + 6 * P) ≤ (L + 1) * (14 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : n * (n * (2 * M + 5) + 2 * n + 2 * P + 7) ≤ n * n * (2 * M + 6) + n * (2 * n + 2 * P + 7) := by
    nlinarith
  have e2 : n * (n * (2 * M + 6) + 6 * P) = n * n * (2 * M + 6) + n * (6 * P) := by ring
  unfold Tb
  nlinarith

/-- **The generator is a polynomial-time TM2 computation** on typed words. -/
noncomputable def genComp : Turing.TM2ComputableInPolyTime Raw.enc (id : List Bool → List Bool) Raw.out :=
  computableT Raw.enc (id : List Bool → List Bool) Raw.out spec (.fA true) 0 11
    (Polynomial.C 200 * (Polynomial.X + 1) ^ 2) fun r => by
    obtain ⟨t, ht, hr⟩ := run_all r
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := sizes r
    refine ⟨t, ?_, hr⟩
    have := poly_bound _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 b6 b7 b8 (out_length_raw r)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    omega

theorem genComp_fin : ∀ k, Finite (genComp.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

/-- **Output length bound** (for composing with `UGB.ubComp`). -/
theorem out_length_le : ∃ p : Polynomial ℕ, ∀ r : Raw, r.out.length ≤ p.eval r.enc.length := by
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, fun r => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := sizes r
  have hO := out_length_raw r
  have := poly_bound _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 b6 b7 b8 hO
  have hT : r.out.length ≤ Tb r.n.bits.length r.s.bits.length r.n r.s (ecnt r.tbl) (Mv r.s r.tbl)
      (Pv r.s r.tbl) r.out.length := by unfold Tb; omega
  omega

end MCB

#print axioms MCB.genComp
#print axioms MCB.genComp_fin
#print axioms MCB.out_length_le
