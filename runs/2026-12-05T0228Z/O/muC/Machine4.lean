import Closure.MUCMachine3

/-!
# O155 reader C, Min-UnCut converter: the stream, its length, the full run, polynomial time (run 2026-12-05T0228Z)

`MUC.convComp : TM2ComputableInPolyTime ORaw.enc id ORaw.out` on typed words `frame n.bits ++ tbl ++ frame thr.bits`.
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MUC

/-- The typed input: a frozen Min-UnCut output word (`n`, the `n × n` table, the threshold). -/
structure ORaw where
  n : ℕ
  thr : ℕ
  tbl : List Bool
  len : tbl.length = n * n

def ORaw.enc (r : ORaw) : List Bool := frm r.n.bits ++ r.tbl ++ frm r.thr.bits

/-- The pair stream: `n`, the edge count, the edges `u < v`, the threshold (binary, reader C's code). -/
def ORaw.out (r : ORaw) : List Bool :=
  tk r.n ++ tk (edgesOf r.n r.tbl).length ++ (edgesOf r.n r.tbl).flatMap pc ++ lits (tr r.thr.bits)

/-! ## `rowsL` is `edgesOf` -/

theorem entL_eq (u : ℕ) : ∀ (xs : List Bool) (c0 a : ℕ),
    entL u c0 a xs = ((List.range' c0 xs.length).filter
      (fun v => decide (c0 + a ≤ v) && xs.getD (v - c0) false)).map (fun v => (u, v))
  | [], c0, a => by simp [entL]
  | x :: xs, c0, a + 1 => by
    rw [entL, entL_eq u xs (c0 + 1) a, List.length_cons, List.range'_succ, List.filter_cons]
    simp only [show ¬ (c0 + (a + 1) ≤ c0) by omega, decide_false, Bool.false_and, Bool.false_eq_true,
      ite_false]
    congr 1
    apply List.filter_congr
    intro v hv
    rw [List.mem_range'_1] at hv
    rw [show v - c0 = (v - (c0 + 1)) + 1 by omega, List.getD_cons_succ, show c0 + (a + 1) = c0 + 1 + a by omega]
  | x :: xs, c0, 0 => by
    rw [entL, entL_eq u xs (c0 + 1) 0, List.length_cons, List.range'_succ, List.filter_cons]
    have hf : (List.range' (c0 + 1) xs.length).filter
        (fun v => decide (c0 + 0 ≤ v) && (x :: xs).getD (v - c0) false) =
        (List.range' (c0 + 1) xs.length).filter (fun v => decide (c0 + 1 + 0 ≤ v) && xs.getD (v - (c0 + 1)) false) := by
      apply List.filter_congr
      intro v hv
      rw [List.mem_range'_1] at hv
      rw [show v - c0 = (v - (c0 + 1)) + 1 by omega, List.getD_cons_succ]
      simp only [decide_eq_true (show c0 + 0 ≤ v by omega), decide_eq_true (show c0 + 1 + 0 ≤ v by omega)]
    rw [hf]
    cases x <;> simp

theorem getD_row (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) (u v : ℕ) (hu : u < n) (hv : v < n) :
    ((tbl.drop (u * n)).take n).getD v false = tbl.getD (u * n + v) false := by
  have hin : u * n + v < n * n := by nlinarith
  have hun : u * n + n ≤ n * n := by nlinarith
  rw [List.getD_eq_getElem _ _ (by simp [hl]; omega), List.getD_eq_getElem _ _ (by rw [hl]; exact hin)]
  simp [List.getElem_take, List.getElem_drop]

theorem row_eqL (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) (u : ℕ) (hu : u < n) :
    ((List.range n).filter (fun v => decide (u < v) && tbl.getD (u * n + v) false)).map (fun v => (u, v)) =
    entL u 0 (u + 1) ((tbl.drop (u * n)).take n) := by
  have hun : u * n + n ≤ n * n := by nlinarith
  have hlen : ((tbl.drop (u * n)).take n).length = n := by simp [hl]; omega
  rw [entL_eq, hlen, ← List.range_eq_range']
  congr 1
  apply List.filter_congr
  intro v hv
  rw [List.mem_range] at hv
  rw [Nat.sub_zero, getD_row n tbl hl u v hu hv]
  congr 1
  simp only [decide_eq_decide]; omega

theorem rowsL_eq (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) : ∀ (r i : ℕ), i + r = n →
    (List.range' i r).flatMap (fun u => ((List.range n).filter
      (fun v => decide (u < v) && tbl.getD (u * n + v) false)).map (fun v => (u, v))) = rowsL n i r (tbl.drop (i * n))
  | 0, i, _ => by simp [rowsL]
  | r + 1, i, h => by
    rw [List.range'_succ, List.flatMap_cons, row_eqL n tbl hl i (by omega), rowsL_eq n tbl hl r (i + 1)
      (by omega), rowsL, List.drop_drop]
    congr 3; ring

theorem edgesOf_eq (n : ℕ) (tbl : List Bool) (hl : tbl.length = n * n) : edgesOf n tbl = rowsL n 0 n tbl := by
  have h := rowsL_eq n tbl hl n 0 (by omega)
  rw [← List.range_eq_range', Nat.zero_mul, List.drop_zero] at h
  exact h

/-! ## Lengths -/

theorem entL_len (u : ℕ) : ∀ (xs : List Bool) (c0 a : ℕ), (entL u c0 a xs).length ≤ xs.length
  | [], _, _ => by simp [entL]
  | x :: xs, c0, a + 1 => by have := entL_len u xs (c0 + 1) a; simp [entL]; omega
  | x :: xs, c0, 0 => by have := entL_len u xs (c0 + 1) 0; cases x <;> simp [entL] <;> omega

theorem pc_len (e : ℕ × ℕ) : (pc e).length = 2 * e.1 + 2 * e.2 + 4 := by
  have h : ∀ k, (tk k).length = 2 * k + 2 := fun k => by
    rw [← List.length_reverse, tk_rev]; simp
  simp [pc, h]; omega

theorem entL_pc (u : ℕ) : ∀ (xs : List Bool) (c0 a : ℕ),
    ((entL u c0 a xs).flatMap pc).length ≤ xs.length * (2 * u + 2 * (c0 + xs.length) + 4)
  | [], _, _ => by simp [entL]
  | x :: xs, c0, a + 1 => by
    have := entL_pc u xs (c0 + 1) a
    have hm : xs.length * (2 * u + 2 * (c0 + 1 + xs.length) + 4) ≤
        (xs.length + 1) * (2 * u + 2 * (c0 + (xs.length + 1)) + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [entL, List.length_cons]; omega
  | x :: xs, c0, 0 => by
    have := entL_pc u xs (c0 + 1) 0
    have hm : xs.length * (2 * u + 2 * (c0 + 1 + xs.length) + 4) + (2 * u + 2 * c0 + 4) ≤
        (xs.length + 1) * (2 * u + 2 * (c0 + (xs.length + 1)) + 4) := by nlinarith
    cases x
    · simp only [entL, Bool.false_eq_true, ite_false, List.nil_append, List.length_cons]; omega
    · simp only [entL, ite_true, List.flatMap_append, List.length_append, List.length_cons, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, pc_len]
      omega

theorem rowsL_len (n : ℕ) : ∀ (u r : ℕ) (ws : List Bool), ws.length = r * n → (rowsL n u r ws).length ≤ r * n
  | _, 0, _, _ => by simp [rowsL]
  | u, r + 1, ws, hw => by
    have h1 := entL_len u (ws.take n) 0 (u + 1)
    have h2 := rowsL_len n (u + 1) r (ws.drop n) (by simp [hw]; ring_nf; omega)
    simp only [rowsL, List.length_append]
    have : (ws.take n).length ≤ n := by simp
    nlinarith

theorem rowsL_pc (n : ℕ) : ∀ (u r : ℕ) (ws : List Bool), ws.length = r * n → u + r ≤ n →
    ((rowsL n u r ws).flatMap pc).length ≤ r * (n * (4 * n + 4))
  | _, 0, _, _, _ => by simp [rowsL]
  | u, r + 1, ws, hw, hi => by
    have h1 := entL_pc u (ws.take n) 0 (u + 1)
    have h2 := rowsL_pc n (u + 1) r (ws.drop n) (by simp [hw]; ring_nf; omega) (by omega)
    have ht : (ws.take n).length ≤ n := by simp
    simp only [rowsL, List.flatMap_append, List.length_append]
    have h3 : (ws.take n).length * (2 * u + 2 * (0 + (ws.take n).length) + 4) ≤ n * (4 * n + 4) := by
      have : 2 * u + 2 * (0 + (ws.take n).length) + 4 ≤ 4 * n + 4 := by omega
      exact Nat.mul_le_mul ht this
    nlinarith

theorem lits_len (x : List Bool) : (lits x).length = 2 * x.length := by
  induction x with
  | nil => simp [lits]
  | cons b x ih => simp [lits] at ih ⊢; omega

theorem tr_len (l : List Bool) : (tr l).length = 2 * l.length + 1 := by simp [tr]; omega

/-! ## The full run -/

def init (w : List Bool) : Cfg (Fin 12) MQ := .run .hA (Function.update (fun _ => []) 0 w)

theorem init_eq (w : List Bool) : init w = .run .hA ![w, [], [], [], [], [], [], [], [], [], [], []] := by
  simp only [init]; congr 1; funext k; fin_cases k <;> rfl

/-- The step bound of the run. -/
def Tb (nb tb n E Hl : ℕ) : ℕ :=
  (2 * nb + 1) + nb * (3 * n + 5) + 1 + (n + 1) + n * (n * (6 * n + 12) + 2 * n + 7) + 1 + (3 * tb + 2) +
    (n + 1) + (E + 1) + (Hl + 1) + (Hl + 1) + (n + 1) + ((2 * n + 2 + (2 * E + 2) + Hl) + 1)

theorem run_all (r : ORaw) :
    RL (init r.enc) (.done (Function.update (fun _ => []) 11 r.out))
      (Tb r.n.bits.length r.thr.bits.length r.n (edgesOf r.n r.tbl).length
        ((edgesOf r.n r.tbl).flatMap pc ++ lits (tr r.thr.bits)).length) := by
  obtain ⟨n, th, tbl, hl⟩ := r
  simp only [ORaw.enc, ORaw.out]
  rw [edgesOf_eq n tbl hl]
  set L := rowsL n 0 n tbl with hL
  rw [init_eq, List.append_assoc]
  have h1 := q_frame n.bits (tbl ++ frm th.bits) [] [] [] [] [] [] [] [] [] [] []
  have h2 := q_horner (tbl ++ frm th.bits) [] [] [] [] [] [] [] [] n.bits.reverse 0
  simp only [List.append_nil, horner_bits, List.length_reverse] at h1 h2
  have h3 : RL (.run .hR ![tbl ++ frm th.bits, [], rep n, [], [], [], [], [], [], [], [], []])
      (.run .sp ![tbl ++ frm th.bits, [], rep n, [], [], [], [], [], [], [], [], []]) 1 := by cs
  have h4 := q_sp (tbl ++ frm th.bits) [] [] [] [] [] [] [] [] n 0 0
  simp only [Nat.zero_add] at h4
  have h5 := q_rows (frm th.bits) [] [] n n 0 0 tbl [] (by rw [hl]) (by omega)
  simp only [Nat.zero_add, List.append_nil, ← hL] at h5
  have h6 : RL (.run .rs ![frm th.bits, [], [], [], rep n, [], rep n, [], rep L.length, (L.flatMap pc).reverse,
      [], []]) (.run .nA ![frm th.bits, [], [], [], rep n, [], rep n, [], rep L.length, (L.flatMap pc).reverse,
      [], []]) 1 := by cs
  have h7 := q_num [] [] (rep n) [] (rep n) [] (rep L.length) [] [] th.bits [] (L.flatMap pc).reverse
  rw [List.append_nil] at h7
  have h8 := q_hd [] [] [] [] [] (rep n) [] (rep L.length) ((lits (tr th.bits)).reverse ++ (L.flatMap pc).reverse)
    [] n []
  have h9 := q_hd2 [] [] [] [] [] [] (rep n) [] ((lits (tr th.bits)).reverse ++ (L.flatMap pc).reverse) []
    L.length ((tk n).reverse ++ [])
  have h10 := q_mv1 [] [] [] [] [] (rep n) [] [] ((tk L.length).reverse ++ ((tk n).reverse ++ [])) []
    ((lits (tr th.bits)).reverse ++ (L.flatMap pc).reverse) []
  have h11 := q_mv2 [] [] [] [] [] (rep n) [] [] [] []
    (((lits (tr th.bits)).reverse ++ (L.flatMap pc).reverse).reverse ++ [])
    ((tk L.length).reverse ++ ((tk n).reverse ++ []))
  have h12 := q_dU [] [] [] [] [] [] [] [] []
    ((((lits (tr th.bits)).reverse ++ (L.flatMap pc).reverse).reverse ++ []).reverse ++
      ((tk L.length).reverse ++ ((tk n).reverse ++ []))) [] n
  have h13 := q_fl ((((lits (tr th.bits)).reverse ++ (L.flatMap pc).reverse).reverse ++ []).reverse ++
      ((tk L.length).reverse ++ ((tk n).reverse ++ []))) []
  have hall := h1.trans h2 |>.trans h3 |>.trans h4 |>.trans h5 |>.trans h6 |>.trans h7 |>.trans h8 |>.trans h9
    |>.trans h10 |>.trans h11 |>.trans h12 |>.trans h13
  refine RL.mono (hall.cast ?_) ?_
  · simp [List.append_assoc]
  · simp only [Tb, List.length_append, List.length_reverse, List.reverse_append, List.reverse_reverse,
      List.append_nil, tk_rev, List.length_cons, List.length_replicate, List.length_nil]
    linarith

/-! ## Polynomial time -/

theorem bits_len_le (k : ℕ) : k.bits.length ≤ (frm k.bits).length := by
  have : ∀ l : List Bool, (frm l).length = 2 * l.length + 1 := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp [frm, ih]; omega
  rw [this]; omega

theorem frm_len (l : List Bool) : (frm l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frm, ih]; omega

theorem time_bound (r : ORaw) :
    Tb r.n.bits.length r.thr.bits.length r.n (edgesOf r.n r.tbl).length
      ((edgesOf r.n r.tbl).flatMap pc ++ lits (tr r.thr.bits)).length ≤ 200 * (r.enc.length + 1) ^ 2 := by
  obtain ⟨n, th, tbl, hl⟩ := r
  simp only [ORaw.enc, List.length_append, frm_len, hl, lits_len, tr_len]
  rw [edgesOf_eq n tbl hl]
  have hE := rowsL_len n 0 n tbl (by rw [hl])
  have hP := rowsL_pc n 0 n tbl (by rw [hl]) (by omega)
  set nb := n.bits.length
  set tb := th.bits.length
  set E := (rowsL n 0 n tbl).length
  set Pl := ((rowsL n 0 n tbl).flatMap pc).length
  have hn : n ≤ n * n := Nat.le_mul_self n
  have hn3 : n * (n * n) ≤ (n * n) * (n * n) := Nat.mul_le_mul_right _ hn
  set Lw := 2 * nb + 1 + n * n + (2 * tb + 1)
  have hL1 : n * n ≤ Lw := by omega
  have hL2 : nb ≤ Lw := by omega
  have hL3 : tb ≤ Lw := by omega
  have hsq : (n * n) * (n * n) ≤ Lw * Lw := Nat.mul_le_mul hL1 hL1
  have hnb : nb * n ≤ Lw * Lw := Nat.mul_le_mul hL2 (hn.trans hL1)
  unfold Tb
  nlinarith

/-- **The converter's first stage is a polynomial-time TM2 computation** on typed words. -/
noncomputable def convComp : Turing.TM2ComputableInPolyTime ORaw.enc (id : List Bool → List Bool) ORaw.out :=
  computableT ORaw.enc (id : List Bool → List Bool) ORaw.out spec .hA 0 11
    (Polynomial.C 200 * (Polynomial.X + 1) ^ 2) fun r => by
    obtain ⟨t, ht, hr⟩ := run_all r
    refine ⟨t, ?_, hr⟩
    have := time_bound r
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    omega

theorem convComp_fin : ∀ k, Finite (convComp.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MUC

#print axioms MUC.convComp
