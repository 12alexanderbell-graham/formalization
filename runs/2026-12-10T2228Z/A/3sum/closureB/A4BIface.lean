import Closure.A4BProg

/-!
# A4, reader B: interface stubs (run 2026-12-10T2228Z)

Each statement is proved, with exactly this statement, in the file named above it. This file only lets the
writers work in parallel; it is not part of the final chain.
-/

namespace A4B

open ReaderB3S

/-! ## `A4BCore.lean` (writer B1) -/

theorem reach_trans {w : ℕ} {P : List Instr} {c d e : Cfg} {t₁ t₂ : ℕ}
    (h₁ : Reach w P c t₁ d) (h₂ : Reach w P d t₂ e) : Reach w P c (t₁ + t₂) e := by
  sorry

theorem reach_iter {w : ℕ} {P : List Instr} {c d : Cfg} {t : ℕ} (h : Reach w P c t d) :
    (fun s => (step w P s).getD s)^[t] c = d := by
  sorry

/-- The body simulates Anthropic's run, at most 17 steps per step. -/
theorem core (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hW : 4 ≤ W)
    (hN : A4C.NamesOK W P) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (v : Bool) (m' : Int → BitVec W),
      EndStatement.exec P t pc m = some (v, m') →
      ∀ s : Cfg, s.pc = tgt (S sh c') P.length pc → Regs W n s.mem → Inv W m s.mem →
      ∃ t' ≤ 17 * t, ∃ d : Cfg, Reach (2 * W) (prog sh c' P) s t' d ∧
        d.pc = S sh c' + 17 * P.length + (if v then 3 else 0) ∧ Regs W n d.mem ∧ Inv W m' d.mem := by
  sorry

/-! ## `A4BFrame.lean` (writer B2) -/

/-- n = 0: the first instruction jumps to a halt; cell 0 stays 0. -/
theorem zero (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w : ℕ) :
    step w (prog sh c' P) (runFor w (prog sh c' P) 1 (memOfList [0, 0])) = none ∧
      (runFor w (prog sh c' P) 1 (memOfList [0, 0])).mem 0 = 0 := by
  sorry

/-- n ≥ 1: bootstrap, word size, relocation, fix pass, body, exits. -/
theorem solve (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hc' : 1 ≤ c')
    (hWdef : W = c' * (Nat.log 2 n + 1)) (hW : 2 ≤ W) (hN : A4C.NamesOK W P) (hn : 1 ≤ n)
    (he : sh.e ≤ 2) (hj : 16 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j) (hg : ∀ g, sh.out = some g → 1 ≤ g ∧ g ≤ 2)
    (hfix : sh.fix = true → sh.L n = 2 * (n * n) ∧ sh.out = some 2)
    (hsz : 2 ^ sh.j * (n * n) + 16 + sh.L n + sh.M n < 2 ^ (W - 1))
    (xs : List ℤ) (hlen : xs.length = sh.L n)
    (hpres : sh.fix = true → ∀ i < n * n, xs.getD i 0 = 0 ∨ xs.getD i 0 = 1)
    (inp : List ℤ) (hinp : inp.length = sh.L n ∧ ∀ i < sh.L n, inp.getD i 0 = fixList sh n xs i)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 17 * t + overhead sh n,
      step (2 * W) (prog sh c' P) (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))) = none ∧
      OutOK sh W n v m' (runFor (2 * W) (prog sh c' P) t' (memOfList ([0, n] ++ xs.map (enc (2 * W))))).mem := by
  sorry

/-! ## `A4BTime.lean` (writer B3) -/

theorem size_all (j α : ℕ) (hα : α + 2 ≤ 2 ^ j) (c' : ℕ) (hc : j + 8 ≤ c') (n : ℕ) (hn : 1 ≤ n) :
    2 ^ j * (n * n) + 16 + α * (n * n) + 2 * (n * n) < 2 ^ (c' * (Nat.log 2 n + 1) - 1) := by
  sorry

theorem names_all (P : List EndStatement.Instr) :
    ∃ c0 : ℕ, ∀ c' ≥ c0, ∀ n : ℕ, A4C.NamesOK (c' * (Nat.log 2 n + 1)) P := by
  sorry

theorem log2_eq (n : ℕ) : Nat.log2 n = Nat.log 2 n := by
  sorry

end A4B
