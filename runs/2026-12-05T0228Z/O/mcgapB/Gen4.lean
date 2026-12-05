import Closure.MCBGen3

/-!
# O155 reader B, `reading_maxcut_gap`: the generator, assembled (run 2026-12-05T0228Z)

`MCB.genComp : TM2ComputableInPolyTime Raw.enc id Raw.out` (time `200 (|w|+1)²` on every typed word),
`MCB.genComp_fin`, and `MCB.out_length_le` (`|Raw.out r| ≤ 200 (|Raw.enc r|+1)²`).
-/

open StackMachine UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MCB

theorem horner_bits (n : ℕ) : horner 0 n.bits.reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [horner]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h, List.reverse_cons]
    simp only [horner, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]; cases b <;> simp [Nat.bit] <;> omega

theorem frm_length : ∀ l : List Bool, (frm l).length = 2 * l.length + 1
  | [] => rfl
  | b :: l => by simp [frm, frm_length l]; ring

/-! ## Lengths -/

theorem tk_length (k : ℕ) : (tk k).length = 2 * k + 2 := by simp [tk_eq]

theorem wt_length (M : ℕ) (b : Bool) : (wt M b).length ≤ 2 * M + 6 := by
  cases b <;> simp [wt, tk_eq] <;> omega

theorem flatMap_wt_length (M : ℕ) : ∀ l : List Bool, (l.flatMap (wt M)).length ≤ l.length * (2 * M + 6)
  | [] => by simp
  | b :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := wt_length M b; have := flatMap_wt_length M l; nlinarith

theorem zeros_length (M P : ℕ) : ((List.replicate P false).flatMap (wt M)).length = 6 * P := by
  induction P with
  | zero => simp
  | succ P ih => rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih]; simp [wt, tk]; try ring

theorem rowsF_length (n M P : ℕ) : ∀ (r i : ℕ) (ws : List Bool),
    (rowsF n M P i r ws).length ≤ r * (n * (2 * M + 6) + 6 * P)
  | 0, i, ws => by simp [rowsF]
  | r + 1, i, ws => by
    simp only [rowsF, rowOut, List.length_append, zeros_length]
    have h1 := flatMap_wt_length M ((ws.take n).drop i)
    have h2 : ((ws.take n).drop i).length ≤ n := by simp only [List.length_drop, List.length_take]; omega
    have h3 := rowsF_length n M P r (i + 1) (ws.drop n)
    have h4 : ((ws.take n).drop i).length * (2 * M + 6) ≤ n * (2 * M + 6) := Nat.mul_le_mul_right _ h2
    nlinarith

theorem padF_length (M : ℕ) : ∀ q : ℕ, (padF M q).length ≤ q * (2 * M + 6 + 6 * q)
  | 0 => by simp [padF]
  | q + 1 => by
    simp only [padF, List.length_append, zeros_length]
    have := wt_length M true; have := padF_length M q; nlinarith

/-! ## The whole run -/

def init (w : List Bool) : Cfg (Fin 12) GQ := .run (.fA true) (Function.update (fun _ => []) 0 w)

theorem init_eq (w : List Bool) : init w = .run (.fA true) ![w, [], [], [], [], [], [], [], [], [], [], []] := by
  simp only [init]; congr 1; funext k; fin_cases k <;> rfl

/-- The edges, `M`, `P` of a table, as the machine computes them. -/
theorem cnt_ecnt (tbl : List Bool) : cnt false tbl = ecnt tbl := by simp [cnt_eq, ecnt]

/-- The run, with the explicit bound `Tb`. -/
def Tb (nb sb n s E M P O : ℕ) : ℕ :=
  (2 * nb + 1) + nb * (3 * n + 5) + 1 + (n + 1) + (2 * sb + 1) + sb * (3 * s + 5) + 1 + (n * n + 1) +
    (n * n + 1) + (2 * (s + E) + 3) + (2 * n + 2 * P + 4) + n * (n * (2 * M + 5) + 2 * n + 2 * P + 7) + 1 +
    (P * (2 * M + 2 * P + 6) + 1) + (n + 1) + (n + 1) + (M + 1) + (O + 1)

theorem run_all (r : Raw) : RL (init r.enc) (.done (Function.update (fun _ => []) 11 r.out))
    (Tb r.n.bits.length r.s.bits.length r.n r.s (ecnt r.tbl) (Mv r.s r.tbl) (Pv r.s r.tbl) r.out.length) := by
  obtain ⟨n, s, tbl, hl, hs⟩ := r
  simp only [Raw.enc, Raw.out]
  set E := ecnt tbl with hE
  set M := Mv s tbl with hM
  set P := Pv s tbl with hP
  have hMv : max s E = M := rfl
  have hPv : s - E = P := by simp only [hP, Pv, Mv, ← hE]; omega
  set O3 := (padF M P).reverse ++ ((rowsF n M P 0 n tbl).reverse ++ (tk (n + P)).reverse) with hO3
  have hout : stream n s tbl = O3.reverse := by
    rw [stream_eq n s tbl hl, hO3]; simp [List.append_assoc]; rfl
  rw [init_eq, hout, List.append_assoc]
  have h1 := ph_frame true n.bits (frm s.bits ++ tbl) [] [] [] [] [] [] [] [] [] [] []
  have h2 := ph_horner true (frm s.bits ++ tbl) [] [] [] [] [] [] [] [] n.bits.reverse 0
  simp only [List.append_nil, horner_bits, List.length_reverse] at h1 h2
  have h3 : RL (.run (.hR true) ![frm s.bits ++ tbl, [], rep n, [], [], [], [], [], [], [], [], []])
      (.run .sp ![frm s.bits ++ tbl, [], rep n, [], [], [], [], [], [], [], [], []]) 1 := by cs
  have h4 := ph_sp (frm s.bits ++ tbl) [] [] [] [] [] [] [] [] n 0 0
  have h5 := ph_frame false s.bits tbl [] [] [] (rep n) (rep n) [] [] [] [] [] []
  have h6 := ph_horner false tbl (rep n) (rep n) [] [] [] [] [] [] s.bits.reverse 0
  simp only [Nat.zero_add, List.append_nil, horner_bits, List.length_reverse] at h4 h5 h6
  have h7 : RL (.run (.hR false) ![tbl, [], rep s, [], rep n, rep n, [], [], [], [], [], []])
      (.run (.ct false) ![tbl, [], rep s, [], rep n, rep n, [], [], [], [], [], []]) 1 := by cs
  have h8 := ph_ct [] (rep s) (rep n) (rep n) [] [] [] [] [] tbl false [] 0
  have h9 := ph_bk [] (rep s) (rep n) (rep n) (rep E) [] [] [] [] [] tbl.reverse []
  have h10 := ph_pm tbl [] [] (rep n) (rep n) [] [] [] s E 0 0
  simp only [Nat.zero_add, List.append_nil, cnt_ecnt, ← hE, List.reverse_reverse, List.length_reverse, hMv, hPv]
    at h8 h9 h10
  have h11 := ph_header tbl [] (rep n) [] (rep M) [] [] n P []
  have h12 := ph_rows [] [] [] n M P n 0 tbl ((tk (n + P)).reverse ++ []) (by rw [hl]) (by omega)
  simp only [Nat.zero_add, List.append_nil] at h11 h12
  have h13 : RL (.run .r0 ![[], [], [], [], rep n, [], [], rep M, rep P, rep n,
      (rowsF n M P 0 n tbl).reverse ++ (tk (n + P)).reverse, []])
      (.run .pd0 ![[], [], [], [], rep n, [], [], rep M, rep P, rep n,
      (rowsF n M P 0 n tbl).reverse ++ (tk (n + P)).reverse, []]) 1 := by cs
  have h14 := ph_pad [] [] (rep n) [] [] (rep n) [] M P ((rowsF n M P 0 n tbl).reverse ++ (tk (n + P)).reverse)
  have h15 := ph_d1 [] [] [] [] [] [] (rep M) [] (rep n) O3 [] n
  have h16 := ph_d2 [] [] [] [] [] [] [] (rep M) [] O3 [] n
  have h17 := ph_d3 [] [] [] [] [] [] [] [] [] O3 [] M
  have h18 := ph_fl O3 []
  simp only [List.append_nil] at h18
  have hall := h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <| h6.trans <| h7.trans <| h8.trans <|
    h9.trans <| h10.trans <| h11.trans <| h12.trans <| h13.trans <| h14.trans <| h15.trans <| h16.trans <|
    h17.trans h18
  refine RL.mono hall (le_of_eq ?_)
  simp only [Tb, hl, List.length_reverse]
  have : O3.reverse.length = O3.length := List.length_reverse
  simp only [List.length_reverse] at this ⊢
  ring

end MCB
