import Closure.MCEGen4

/-!
# O155 readers A and C: the edge-list generator, assembled (run 2026-12-05T0228Z)

* `MCB.genEComp c : Turing.TM2ComputableInPolyTime MCB.Raw.enc id (MCB.Raw.outE c)`, time `400 (|w| + 1)²`;
* `MCB.genEComp_fin c`: every stack alphabet is `Bool`.
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MCBE

variable {κ : Bool}

/-- After the header: `tk M` for reader C, nothing for reader A. -/
theorem q_hdrM (s0 s5 s8 : List Bool) (n m : ℕ) (o : List Bool) :
    RLE κ (.run (if κ then .em .hdr else .r0) ![s0, [], [], [], rep n, s5, [], rep m, s8, true :: [], o, []])
      (.run .r0 ![s0, [], [], [], rep n, s5, rep 0, rep m, s8, rep (0 + 1),
        (if κ then (tk m).reverse else []) ++ o, []]) (2 * m + 2) := by
  cases κ with
  | false => exact RLE.mono ((RLE.refl _).cast (by simp)) (by omega)
  | true =>
    have h1 := q_copyM (κ := true) .hdr s0 [] [] (rep n) s5 [] s8 [true] [] m o
    have h2 : RLE true (.run (.emb .hdr) ![s0, [], [], [], rep n, s5, [], rep m, s8, [true], (tk m).reverse ++ o, []])
        (.run .r0 ![s0, [], [], [], rep n, s5, rep 0, rep m, s8, rep (0 + 1), (tk m).reverse ++ o, []]) 1 := by
      cse
    exact RLE.mono ((h1.trans h2).cast (by simp)) (by omega)

def initE (w : List Bool) : Cfg (Fin 12) EQ := .run (.fA true) (Function.update (fun _ => []) 0 w)

theorem initE_eq (w : List Bool) : initE w = .run (.fA true) ![w, [], [], [], [], [], [], [], [], [], [], []] := by
  simp only [initE]; congr 1; funext k; fin_cases k <;> rfl

/-- The run's step bound. -/
def TbE (nb sb n s E M P O : ℕ) : ℕ :=
  (2 * nb + 1) + nb * (3 * n + 5) + 1 + (n + 1) + (2 * sb + 1) + sb * (3 * s + 5) + 1 + (n * n + 1) +
    (n * n + 1) + (2 * (s + E) + 3) + (2 * n + 2) + (2 * M + 2) + n * (n * (2 * M + 4 * n + 13) + 2 * n + 6) + 1 +
    (P * (4 * n + 2 * M + 9) + 1) + 1 + (n + 1) + (n + 2) + (M + 1) + (n + 1) + (O + 1)

theorem run_allE (r : Raw) : RLE κ (initE r.enc) (.done (Function.update (fun _ => []) 11 (Raw.outE κ r)))
    (TbE r.n.bits.length r.s.bits.length r.n r.s (ecnt r.tbl) (Mv r.s r.tbl) (Pv r.s r.tbl)
      (Raw.outE κ r).length) := by
  obtain ⟨n, s, tbl, hl, hs⟩ := r
  simp only [Raw.enc, Raw.outE]
  set E := ecnt tbl with hE
  set M := Mv s tbl with hM
  set P := Pv s tbl with hP
  have hMv : max s E = M := rfl
  have hPv : s - E = P := by simp only [hP, Pv, Mv, ← hE]; omega
  set O1 := (if κ then (tk M).reverse else []) ++ (tk (n + 1)).reverse with hO1
  set O3 := lf κ ++ ((padE κ M n P).reverse ++ ((rowsE κ n M 0 n tbl).reverse ++ O1)) with hO3
  have hout : streamE κ n s tbl = O3.reverse := by
    rw [streamE_eq κ n s tbl hl, hO3, hO1]
    cases κ <;> simp [List.append_assoc, hM, hP]
  rw [initE_eq, hout, List.append_assoc]
  have h1 := q_frame (κ := κ) true n.bits (frm s.bits ++ tbl) [] [] [] [] [] [] [] [] [] [] []
  have h2 := q_horner (κ := κ) true (frm s.bits ++ tbl) [] [] [] [] [] [] [] [] n.bits.reverse 0
  simp only [List.append_nil, horner_bits, List.length_reverse] at h1 h2
  have h3 : RLE κ (.run (.hR true) ![frm s.bits ++ tbl, [], rep n, [], [], [], [], [], [], [], [], []])
      (.run .sp ![frm s.bits ++ tbl, [], rep n, [], [], [], [], [], [], [], [], []]) 1 := by cse
  have h4 := q_sp (κ := κ) (frm s.bits ++ tbl) [] [] [] [] [] [] [] [] n 0 0
  have h5 := q_frame (κ := κ) false s.bits tbl [] [] [] (rep n) (rep n) [] [] [] [] [] []
  have h6 := q_horner (κ := κ) false tbl (rep n) (rep n) [] [] [] [] [] [] s.bits.reverse 0
  simp only [Nat.zero_add, List.append_nil, horner_bits, List.length_reverse] at h4 h5 h6
  have h7 : RLE κ (.run (.hR false) ![tbl, [], rep s, [], rep n, rep n, [], [], [], [], [], []])
      (.run (.ct false) ![tbl, [], rep s, [], rep n, rep n, [], [], [], [], [], []]) 1 := by cse
  have h8 := q_ct (κ := κ) [] (rep s) (rep n) (rep n) [] [] [] [] [] tbl false [] 0
  have h9 := q_bk (κ := κ) [] (rep s) (rep n) (rep n) (rep E) [] [] [] [] [] tbl.reverse []
  have h10 := q_pm (κ := κ) tbl [] [] (rep n) (rep n) [] [] [] s E 0 0
  simp only [Nat.zero_add, List.append_nil, cnt_ecnt, ← hE, List.reverse_reverse, List.length_reverse, hMv, hPv]
    at h8 h9 h10
  have h11 := q_header (κ := κ) tbl [] (rep n) [] (rep M) (rep P) [] [] n []
  have h12 := q_hdrM (κ := κ) tbl (rep n) (rep P) n M ((tk (n + 1)).reverse ++ [])
  have h13 := q_rows (κ := κ) [] (rep P) [] n M n 0 tbl
    ((if κ then (tk M).reverse else []) ++ ((tk (n + 1)).reverse ++ [])) (by rw [hl]) (by omega)
  simp only [Nat.zero_add, List.append_nil] at h11 h12 h13
  have h14 : RLE κ (.run .r0 ![[], [], [], [], rep n, [], rep n, rep M, rep P, rep (n + 1),
      (rowsE κ n M 0 n tbl).reverse ++ O1, []])
      (.run .pd0 ![[], [], [], [], rep n, [], rep n, rep M, rep P, rep (n + 1),
      (rowsE κ n M 0 n tbl).reverse ++ O1, []]) 1 := by cse
  have h15 := q_pad (κ := κ) [] [] [] (rep n) (rep (n + 1)) [] n M P ((rowsE κ n M 0 n tbl).reverse ++ O1)
  have h16 : RLE κ (.run .fin0 ![[], [], [], [], rep n, [], rep n, rep M, [], rep (n + 1),
      (padE κ M n P).reverse ++ ((rowsE κ n M 0 n tbl).reverse ++ O1), []])
      (.run .d1 ![[], [], [], [], rep n, [], rep n, rep M, [], rep (n + 1), O3, []]) 1 := by
    rw [hO3]; cse
  have h17 := q_d1 (κ := κ) [] [] [] [] [] (rep n) (rep M) [] (rep (n + 1)) O3 [] n
  have h18 := q_d2 (κ := κ) [] [] [] [] [] [] (rep n) (rep M) [] O3 [] (n + 1)
  have h19 := q_d3 (κ := κ) [] [] [] [] [] [] (rep n) [] [] O3 [] M
  have h20 := q_d4 (κ := κ) [] [] [] [] [] [] [] [] [] O3 [] n
  have h21 := q_fl (κ := κ) O3 []
  simp only [List.append_nil] at h21
  have hall := h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <| h6.trans <| h7.trans <| h8.trans <|
    h9.trans <| h10.trans <| h11.trans <| h12.trans <| h13.trans <| h14.trans <| h15.trans <| h16.trans <|
    h17.trans <| h18.trans <| h19.trans <| h20.trans h21
  refine RLE.mono hall (le_of_eq ?_)
  simp only [TbE, hl, List.length_reverse]
  ring

theorem poly_boundE (nb sb n s E M P O L : ℕ) (h1 : nb ≤ L) (h2 : sb ≤ L) (h3 : n * n ≤ L) (h4 : n ≤ L)
    (h5 : s ≤ L) (h6 : E ≤ L) (h7 : M ≤ L) (h8 : P ≤ L)
    (hO : O ≤ 2 * n + 4 + (2 * M + 2) + n * (n * (2 * M + 4 * n + 14)) + P * (2 * M + 4 * n + 14) + 2) :
    TbE nb sb n s E M P O ≤ 400 * (L + 1) ^ 2 := by
  have a1 : nb * (3 * n + 5) ≤ (L + 1) * (5 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : sb * (3 * s + 5) ≤ (L + 1) * (5 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a3 : n * n * (2 * M + 4 * n + 14) ≤ (L + 1) * (20 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a4 : n * (2 * n + 6) ≤ (L + 1) * (8 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have a5 : P * (4 * n + 2 * M + 14) ≤ (L + 1) * (20 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : n * (n * (2 * M + 4 * n + 13) + 2 * n + 6) ≤ n * n * (2 * M + 4 * n + 14) + n * (2 * n + 6) := by
    nlinarith
  have e2 : n * (n * (2 * M + 4 * n + 14)) = n * n * (2 * M + 4 * n + 14) := by ring
  have e3 : P * (4 * n + 2 * M + 9) ≤ P * (4 * n + 2 * M + 14) := Nat.mul_le_mul_left _ (by omega)
  have e4 : P * (2 * M + 4 * n + 14) = P * (4 * n + 2 * M + 14) := by ring
  unfold TbE
  nlinarith

end MCBE

namespace MCB

open MCBE

/-- **The edge-list generator is a polynomial-time TM2 computation** on typed words (`c = false`: reader A,
`c = true`: reader C). -/
noncomputable def genEComp (c : Bool) :
    Turing.TM2ComputableInPolyTime Raw.enc (id : List Bool → List Bool) (Raw.outE c) :=
  computableT Raw.enc (id : List Bool → List Bool) (Raw.outE c) (specE c) (.fA true) 0 11
    (Polynomial.C 400 * (Polynomial.X + 1) ^ 2) fun r => by
    obtain ⟨t, ht, hr⟩ := run_allE (κ := c) r
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := sizes r
    refine ⟨t, ?_, hr⟩
    have := poly_boundE _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 b6 b7 b8 (outE_length c r)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    omega

theorem genEComp_fin (c : Bool) : ∀ k, Finite ((genEComp c).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MCB

#print axioms MCB.genEComp
#print axioms MCB.genEComp_fin
