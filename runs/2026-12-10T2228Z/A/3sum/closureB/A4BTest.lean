import Closure.A4BProg
open ReaderB3S A4B
/-! `#eval` tests of the reader-B compiler (run 2026-12-10T2228Z). -/
def runB (w : ℕ) (P : List Instr) (mem : ℕ → ℕ) : ℕ → Cfg × ℕ
  | 0 => (⟨0, mem⟩, 0)
  | k + 1 => let r := runB w P mem k; match step w P r.1 with | none => r | some s => (s, r.2 + 1)
def ws (c' n : ℕ) : ℕ := 2 * c' * (Nat.log 2 n + 1)
def t1 : List EndStatement.Instr := [.bltz 1 2, .reject, .accept]
def sh1 : Shape := ⟨1, 1, none, false, 4⟩
-- decision: is the first number negative? n = 1 and n = 20 (first cells come from the saved region)
#eval (runB (ws 6 1) (prog sh1 6 t1) (memOfList ([0, 1] ++ [enc (ws 6 1) (-5)])) 3000).1.mem 0
#eval (runB (ws 6 1) (prog sh1 6 t1) (memOfList ([0, 1] ++ [enc (ws 6 1) 5])) 3000).1.mem 0
#eval (runB (ws 6 0) (prog sh1 6 t1) (memOfList [0, 0]) 3000).1.mem 0
-- n = 20: answer depends on input number 16 (cell 17 of Anthropic, reader cell 18, not saved)
def t1b : List EndStatement.Instr := [.bltz 17 2, .reject, .accept]
def inp20 (x : ℤ) : List ℕ := (List.range 20).map fun i => enc (ws 6 20) (if i = 16 then x else (i : ℤ) - 3)
#eval (runB (ws 6 20) (prog sh1 6 t1b) (memOfList ([0, 20] ++ inp20 (-1))) 30000).1.mem 0
#eval (runB (ws 6 20) (prog sh1 6 t1b) (memOfList ([0, 20] ++ inp20 7)) 30000).1.mem 0
-- first input cell (saved) negative = -3: cell 1 of Anthropic
#eval (runB (ws 6 20) (prog sh1 6 t1) (memOfList ([0, 20] ++ inp20 7)) 30000).1.mem 0
-- output (min,+ shape g = 1), n = 1: out cell 4 := cell1 + cell2 via indirect store through cell -7
def t2 : List EndStatement.Instr := [.add 9 1 2, .one 10, .add 11 10 10, .add (-7) 11 10, .store (-7) 9, .accept]
def sh2 : Shape := ⟨2, 2, some 1, false, 4⟩
#eval let r := runB (ws 6 1) (prog sh2 6 t2) (memOfList ([0, 1] ++ [enc (ws 6 1) (-5), enc (ws 6 1) 3])) 3000
  (r.1.mem 4, enc (ws 6 1) (-2), r.2)
-- APSP shape (g = 2, fix): n = 1: flag cell 1, weight cell 2; Anthropic out: cell 3 := 2·weight, cell 4 := 2·flag
def t3 : List EndStatement.Instr := [.add 3 2 2, .add 4 1 1, .accept]
def sh3 : Shape := ⟨2, 2, some 2, true, 4⟩
#eval let r := runB (ws 6 1) (prog sh3 6 t3) (memOfList ([0, 1] ++ [0, enc (ws 6 1) 7])) 3000
  (r.1.mem 4, r.1.mem 5)
#eval let r := runB (ws 6 1) (prog sh3 6 t3) (memOfList ([0, 1] ++ [1, enc (ws 6 1) (-7)])) 3000
  (r.1.mem 4, r.1.mem 5, enc (ws 6 1) (-14))
