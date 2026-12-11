import Closure.A4BKProg

/-! # A4, reader B, Corollary 39: interface stubs (run 2026-12-10T2228Z). Not part of the final chain. -/

namespace A4BK

open ReaderB3S

/-! ## `A4BKCore.lean` (writer K1) -/

theorem reach_trans {w : ℕ} {P : List Instr} {c d e : Cfg} {t₁ t₂ : ℕ}
    (h₁ : Reach w P c t₁ d) (h₂ : Reach w P d t₂ e) : Reach w P c (t₁ + t₂) e := by
  sorry

theorem reach_iter {w : ℕ} {P : List Instr} {c d : Cfg} {t : ℕ} (h : Reach w P c t d) :
    (fun s => (step w P s).getD s)^[t] c = d := by
  sorry

theorem core (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hW : 4 ≤ W)
    (hN : A4C.NamesOK W P) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (v : Bool) (m' : Int → BitVec W),
      EndStatement.exec P t pc m = some (v, m') →
      ∀ s : Cfg, s.pc = tgt (S sh c') P.length pc → Regs W n s.mem → Inv W m s.mem →
      ∃ t' ≤ 17 * t, ∃ d : Cfg, Reach (2 * W) (prog sh c' P) s t' d ∧
        d.pc = S sh c' + 17 * P.length + (if v then 3 else 0) ∧ Regs W n d.mem ∧ Inv W m' d.mem := by
  sorry

/-! ## `A4BKFrame.lean` (writer K2) -/

theorem zero (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w : ℕ) :
    step w (prog sh c' P) (runFor w (prog sh c' P) 1 (memOfList [0, 0])) = none ∧
      (runFor w (prog sh c' P) 1 (memOfList [0, 0])).mem 0 = 0 := by
  sorry

theorem solve (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hc' : 1 ≤ c')
    (hWdef : W = c' * (Nat.log 2 n + 1)) (hW : 2 ≤ W) (hN : A4C.NamesOK W P) (hn : 1 ≤ n)
    (hsh : sh.α = sh.k * sh.k ∧ sh.e = 2 ∧ sh.out = none ∧ sh.fix = false)
    (hj : 16 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j)
    (hsz : 2 ^ sh.j * (n * n) + 16 + sh.L n < 2 ^ (W - 1))
    (xs : List ℤ) (hlen : xs.length = (pairs sh.k).length * (n * n))
    (inp : List ℤ) (hinp : inp.length = sh.L n ∧ ∀ a < sh.L n, inp.getD a 0 = expand sh.k n xs a)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 17 * t + overheadK sh n,
      step (2 * W) (prog sh c' P) (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))) = none ∧
      (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))).mem 0 = if v then 1 else 0 := by
  sorry

end A4BK
