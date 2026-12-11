import Closure.A4AProg
open Reader3SA A4A
/-! `#eval` tests of the reader-A compiler (run 2026-12-10T2228Z). -/
def runA (w : ℕ) (P : List Instr) (s : State) : ℕ → State × ℕ
  | 0 => (s, 0)
  | k + 1 => match step w P s with | none => (s, 0) | some s' => let r := runA w P s' k; (r.1, r.2 + 1)
def ws (c' n : ℕ) : ℕ := 2 * c' * Nat.clog 2 (n + 2)
def go (sh : Shape) (P : List EndStatement.Instr) (n : ℕ) (xs : List ℤ) : State × ℕ :=
  runA (ws 6 n) (prog sh 6 P) ⟨0, initMem (ws 6 n) n xs.length (fun i => xs.get i)⟩ 100000
def t1 : List EndStatement.Instr := [.bltz 1 2, .reject, .accept]
def sh1 : Shape := ⟨1, 1, none, false, 4⟩
#eval ((go sh1 t1 1 [-5]).1.mem 0, (go sh1 t1 1 [5]).1.mem 0, (go sh1 t1 0 []).1.mem 0)
def t1b : List EndStatement.Instr := [.bltz 17 2, .reject, .accept]
def inp20 (x : ℤ) : List ℤ := (List.range 20).map fun i => if i = 16 then x else (i : ℤ) - 3
#eval ((go sh1 t1b 20 (inp20 (-1))).1.mem 0, (go sh1 t1b 20 (inp20 7)).1.mem 0, (go sh1 t1 20 (inp20 7)).1.mem 0,
  (go sh1 t1b 20 (inp20 7)).2)
-- (min,+) shape, n = 1: out cell 1 := cell1 + cell2 through a store via cell -7
def t2 : List EndStatement.Instr := [.add 9 1 2, .one 10, .add 11 10 10, .add (-7) 11 10, .store (-7) 9, .accept]
def sh2 : Shape := ⟨2, 2, some 1, false, 4⟩
#eval let r := go sh2 t2 1 [-5, 3]; (r.1.mem 1, enc (ws 6 1) (-2))
-- (min,+) shape, n = 3 (outputs at cells 1..9, all staged): out a := cell (1 + a) + 1 for a < 9 (L = 18)
def t4 : List EndStatement.Instr :=
  [.one 100] ++ (List.range 9).map (fun a => EndStatement.Instr.add (19 + a) (1 + a) 100) ++ [.accept]
#eval let r := go sh2 t4 3 ((List.range 18).map fun i => (i : ℤ) * 10 - 40)
  ((List.range 10).map fun c => dec (ws 6 3) (r.1.mem c))
-- n = 5 (outputs at cells 1..25: 1..15 staged, 16..25 direct)
def t5 : List EndStatement.Instr :=
  [.one 100] ++ (List.range 25).map (fun a => EndStatement.Instr.add (51 + a) (1 + a) 100) ++ [.accept]
#eval let r := go sh2 t5 5 ((List.range 50).map fun i => (i : ℤ) - 7)
  ((List.range 27).map fun c => dec (ws 6 5) (r.1.mem c))
-- APSP shape, n = 1: flag cell 1, weight cell 2; Anthropic out: cell 3 := 2·weight (flag slot), cell 4 := 2·flag
def t3 : List EndStatement.Instr := [.add 3 2 2, .add 4 1 1, .accept]
def sh3 : Shape := ⟨2, 2, some 2, true, 4⟩
#eval let r := go sh3 t3 1 [0, 7]; (r.1.mem 1, r.1.mem 2)
#eval let r := go sh3 t3 1 [1, -7]; (dec (ws 6 1) (r.1.mem 1), r.1.mem 2)
