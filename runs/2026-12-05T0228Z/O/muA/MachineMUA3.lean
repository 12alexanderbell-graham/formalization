import Closure.MUAMachine2

/-!
# O155 reader A, Min-UnCut: the generator assembled (run 2026-12-05T0228Z)

* `MUA.genU : Turing.TM2ComputableInPolyTime MUA.RawU.enc id MUA.RawU.out`, time `100 (|w| + 1)²`;
* `MUA.genU_fin`: every stack alphabet is `Bool`.
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MUA

theorem eU_length (e : ℕ × ℕ) : (eU e).length = 2 * e.1 + 2 * e.2 + 6 := by
  simp [eU, entryU, lits, tk_length]; ring

theorem entP_fl (u : ℕ) : ∀ (xs : List Bool) (c0 a : ℕ),
    ((entP u c0 a xs).flatMap eU).length ≤ xs.length * (2 * u + 2 * (c0 + xs.length) + 6)
  | [], c0, a => by simp [entP]
  | x :: xs, c0, a + 1 => by
    have := entP_fl u xs (c0 + 1) a
    simp only [entP, List.length_cons]; nlinarith
  | x :: xs, c0, 0 => by
    have h1 := entP_fl u xs (c0 + 1) 0
    have h3 : ((if x then [(u, c0)] else []).flatMap eU).length ≤ 2 * u + 2 * c0 + 6 := by
      cases x <;> simp [eU_length]
    simp only [entP, List.flatMap_append, List.length_append, List.length_cons]; nlinarith

theorem rowsP_fl (n : ℕ) : ∀ (r u : ℕ) (ws : List Bool), u + r ≤ n →
    ((rowsP n u r ws).flatMap eU).length ≤ r * (n * (4 * n + 6))
  | 0, u, ws, _ => by simp [rowsP]
  | r + 1, u, ws, h => by
    have h1 := entP_fl u (ws.take n) 0 (u + 1)
    have h2 : (ws.take n).length ≤ n := by simp
    have h3 := rowsP_fl n r (u + 1) (ws.drop n) (by omega)
    have h4 : (ws.take n).length * (2 * u + 2 * (0 + (ws.take n).length) + 6) ≤ n * (4 * n + 6) :=
      Nat.mul_le_mul h2 (by omega)
    simp only [rowsP, List.flatMap_append, List.length_append]; nlinarith

theorem flat_eU (l : List (ℕ × ℕ)) : l.flatMap (fun e => entryU e.1 e.2) = l.flatMap eU := rfl

def initU (w : List Bool) : Cfg (Fin 12) UQ := .run .fA (Function.update (fun _ => []) 0 w)

theorem initU_eq (w : List Bool) : initU w = .run .fA ![w, [], [], [], [], [], [], [], [], [], [], []] := by
  simp only [initU]; congr 1; funext k; fin_cases k <;> rfl

def TbU (nb n tb O : ℕ) : ℕ :=
  (2 * nb + 1) + nb * (3 * n + 5) + 1 + (n + 1) + (2 * n + 2) + n * (n * (4 * n + 13) + 2 * n + 6) + 2 +
    (2 * tb + 1 + 1) + (n + 1) + (n + 2) + 1 + (n + 1) + (O + 1)

theorem lits_length (x : List Bool) : (lits x).length = 2 * x.length := by
  induction x with
  | nil => simp [lits]
  | cons b x ih => simp [lits] at ih ⊢; omega

theorem run_allU (r : RawU) : RLU (initU r.enc) (.done (Function.update (fun _ => []) 11 r.out))
    (TbU r.n.bits.length r.n r.t.bits.length r.out.length) := by
  obtain ⟨n, tbl, t, hl⟩ := r
  simp only [RawU.enc, RawU.out]
  set R := ((rowsP n 0 n tbl).flatMap eU).reverse ++ (tk n).reverse with hR
  set O3 := (lits (frm t.bits)).reverse ++ ([false, false] ++ R) with hO3
  have hout : streamU n tbl t = O3.reverse := by
    simp [streamU, hO3, hR, lits, List.append_assoc, flat_eU]
  rw [initU_eq, hout, List.append_assoc]
  have h1 := q_frame n.bits (tbl ++ frm t.bits) [] [] [] [] [] [] [] [] [] [] []
  have h2 := q_horner (tbl ++ frm t.bits) [] [] [] [] [] [] [] [] n.bits.reverse 0
  simp only [List.append_nil, horner_bits, List.length_reverse] at h1 h2
  have h3 : RLU (.run .hR ![tbl ++ frm t.bits, [], rep n, [], [], [], [], [], [], [], [], []])
      (.run .sp ![tbl ++ frm t.bits, [], rep n, [], [], [], [], [], [], [], [], []]) 1 := by csu
  have h4 := q_sp (tbl ++ frm t.bits) [] [] [] [] [] [] [] [] n 0 0
  simp only [Nat.zero_add] at h4
  have h5 := q_header (tbl ++ frm t.bits) [] (rep n) [] [] [] [] [] n []
  have h6 := q_rows (frm t.bits) [] [] [] n n 0 tbl ((tk n).reverse ++ []) (by rw [hl]) (by omega)
  simp only [Nat.zero_add, List.append_nil] at h5 h6
  have h7 : RLU (.run .r0 ![frm t.bits, [], [], [], rep n, [], rep n, [], [], rep (n + 1), R, []])
      (.run .cp ![frm t.bits, [], [], [], rep n, [], rep n, [], [], rep (n + 1), [false, false] ++ R, []]) 2 :=
    RLU.trans (T₁ := 1) (T₂ := 1) (b := .run .fin0 ![frm t.bits, [], [], [], rep n, [], rep n, [], [],
      rep (n + 1), R, []]) (by csu) (by csu)
  have h8 := q_cp [] [] [] (rep n) [] (rep n) [] [] (rep (n + 1)) [] (frm t.bits) ([false, false] ++ R)
  have h9 := q_d1 [] [] [] [] [] (rep n) [] [] (rep (n + 1)) O3 [] n
  have h10 := q_d2 [] [] [] [] [] [] (rep n) [] [] O3 [] (n + 1)
  have h11 : RLU (.run .d3 ![[], [], [], [], [], [], rep n, [], [], [], O3, []])
      (.run .d4 ![[], [], [], [], [], [], rep n, [], [], [], O3, []]) 1 := by csu
  have h12 := q_d4 [] [] [] [] [] [] [] [] [] O3 [] n
  have h13 := q_fl O3 []
  simp only [List.append_nil] at h13
  have hall := h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <| h6.trans <| h7.trans <| h8.trans <|
    h9.trans <| h10.trans <| h11.trans <| h12.trans h13
  refine RLU.mono hall (le_of_eq ?_)
  simp only [TbU, hl, List.length_reverse, frm_length]
  ring

theorem enc_lengthU (r : RawU) : r.enc.length = (2 * r.n.bits.length + 1) + r.n * r.n + (2 * r.t.bits.length + 1) := by
  simp [RawU.enc, frm_length, r.len]; omega

theorem out_lengthU (r : RawU) : r.out.length ≤ 2 * r.n + 2 + r.n * (r.n * (4 * r.n + 6)) + 2 +
    2 * (2 * r.t.bits.length + 1) := by
  simp only [RawU.out, streamU, flat_eU, List.length_append, tk_length, lits_length, frm_length, List.length_cons,
    List.length_nil]
  have := rowsP_fl r.n r.n 0 r.tbl (by omega)
  omega

theorem poly_boundU (nb n tb O L : ℕ) (h1 : nb ≤ L) (h3 : n * n ≤ L) (h4 : n ≤ L) (h5 : tb ≤ L)
    (hO : O ≤ 2 * n + 2 + n * (n * (4 * n + 6)) + 2 + 2 * (2 * tb + 1)) :
    TbU nb n tb O ≤ 100 * (L + 1) ^ 2 := by
  have a1 : nb * (3 * n + 5) ≤ (L + 1) * (5 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : n * n * (4 * n + 13) ≤ (L + 1) * (17 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a4 : n * (2 * n + 6) ≤ (L + 1) * (8 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a5 : n * n * (4 * n + 6) ≤ (L + 1) * (10 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : n * (n * (4 * n + 13) + 2 * n + 6) = n * n * (4 * n + 13) + n * (2 * n + 6) := by ring
  have e2 : n * (n * (4 * n + 6)) = n * n * (4 * n + 6) := by ring
  unfold TbU
  nlinarith

/-- **The generator is a polynomial-time TM2 computation** on frozen output words. -/
noncomputable def genU : Turing.TM2ComputableInPolyTime RawU.enc (id : List Bool → List Bool) RawU.out :=
  computableT RawU.enc (id : List Bool → List Bool) RawU.out specU .fA 0 11
    (Polynomial.C 100 * (Polynomial.X + 1) ^ 2) fun r => by
    obtain ⟨t, ht, hr⟩ := run_allU r
    refine ⟨t, ?_, hr⟩
    have hL := enc_lengthU r
    have hnn : r.n ≤ r.n * r.n := Nat.le_mul_self _
    have := poly_boundU r.n.bits.length r.n r.t.bits.length r.out.length r.enc.length (by omega) (by omega)
      (by omega) (by omega) (out_lengthU r)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    omega

theorem genU_fin : ∀ k, Finite (genU.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MUA

#print axioms MUA.genU
#print axioms MUA.genU_fin
