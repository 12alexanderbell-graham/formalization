import Closure.A4BKProg
open ReaderB3S A4BK
/-! `#eval` tests of the clique copy loop (run 2026-12-10T2228Z). -/
def runB (w : ℕ) (P : List Instr) (mem : ℕ → ℕ) : ℕ → Cfg
  | 0 => ⟨0, mem⟩
  | k + 1 => let r := runB w P mem k; match step w P r with | none => r | some s => s
def ws (c' n : ℕ) : ℕ := 2 * c' * (Nat.log 2 n + 1)
def sh : Shape := ⟨3, 9, 2, none, false, 4⟩
def inp (neg : ℕ) : List ℕ := (List.range 12).map fun i => enc (ws 6 2) (if i = neg then -1 else 5)
def allneg : List ℕ := (List.range 12).map fun _ => enc (ws 6 2) (-1)
def t (c : Int) : List EndStatement.Instr := [.bltz c 2, .reject, .accept]
-- block (1,2) = b 5, entry 3: Anthropic cell 24 <- input 11; block (0,1) entry 0: cell 5 <- input 0;
-- block (0,2) = b 2, entry 1: cell 10 <- input 5; block (1,0) = b 3: cell 13 stays 0
#eval [(runB (ws 6 2) (prog sh 6 (t 24)) (memOfList ([0, 2] ++ inp 11)) 5000).mem 0,
       (runB (ws 6 2) (prog sh 6 (t 24)) (memOfList ([0, 2] ++ inp 10)) 5000).mem 0,
       (runB (ws 6 2) (prog sh 6 (t 5)) (memOfList ([0, 2] ++ inp 0)) 5000).mem 0,
       (runB (ws 6 2) (prog sh 6 (t 10)) (memOfList ([0, 2] ++ inp 5)) 5000).mem 0,
       (runB (ws 6 2) (prog sh 6 (t 13)) (memOfList ([0, 2] ++ allneg)) 5000).mem 0,
       (runB (ws 6 2) (prog sh 6 (t 36)) (memOfList ([0, 2] ++ allneg)) 5000).mem 0]
