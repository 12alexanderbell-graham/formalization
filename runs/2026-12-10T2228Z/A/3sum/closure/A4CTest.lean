import Closure.A4CProg
open Reader3SC A4C
def runN {R} (w n : ℕ) (P : List (Instr R)) (inp : ℕ → ℕ) : ℕ → Config R → Config R × ℕ
  | 0, c => (c, 0)
  | k+1, c => match stepCfg w n P inp c with
    | none => (c, 0)
    | some c' => let r := runN w n P inp k c'; (r.1, r.2 + 1)
def t1 : List EndStatement.Instr := [.bltz 1 2, .reject, .accept]
def sh1 : Shape := ⟨1, 1, none, false⟩
#eval (runN 8 1 (prog sh1 t1) (tapeOf 8 (fun i => if i = 0 then -5 else 0)) 500 (initConfig R)).1.out
#eval (runN 8 1 (prog sh1 t1) (tapeOf 8 (fun i => if i = 0 then 5 else 0)) 500 (initConfig R)).1.out
-- output: n=1, L=2 (cells 1,2), M=1, out cell 3 := cell1 + cell2, via indirect: cell -7 := 3; [[-7]] := cell 9; cell 9 := c1+c2
def t2 : List EndStatement.Instr := [.add 9 1 2, .one 10, .add 11 10 10, .add (-7) 11 10, .store (-7) 9, .accept]
def sh2 : Shape := ⟨2, 2, some (1, 2), false⟩
#eval (runN 8 1 (prog sh2 t2) (tapeOf 8 (fun i => if i = 0 then -5 else if i = 1 then 3 else 0)) 500 (initConfig R)).1.out
-- apsp fix: n=1, L=2: flag cell1, weight cell2; out 2 cells: copy cell2 into cell 3, cell1 into cell 4 (M = 2n^2)
def t3 : List EndStatement.Instr := [.add 3 2 2, .add 4 1 1, .accept]
def sh3 : Shape := ⟨2, 2, some (2, 2), true⟩
#eval (runN 8 1 (prog sh3 t3) (tapeOf 8 (fun i => if i = 0 then 0 else if i = 1 then 7 else 0)) 500 (initConfig R))
  |>.1.out
#eval (runN 8 1 (prog sh3 t3) (tapeOf 8 (fun i => if i = 0 then 1 else if i = 1 then 7 else 0)) 500 (initConfig R))
  |>.1.out
