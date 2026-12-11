import Closure.A4AProg

/-!
# A4, reader A: interface stubs (run 2026-12-10T2228Z). Not part of the final chain.
-/

namespace A4A

open Reader3SA

/-! ## `A4ACore.lean` (writer A1) -/

theorem reach_trans {w : ℕ} {P : List Instr} {c d e : State} {t₁ t₂ : ℕ}
    (h₁ : Reach w P c t₁ d) (h₂ : Reach w P d t₂ e) : Reach w P c (t₁ + t₂) e := by
  sorry

theorem reach_run {w : ℕ} {P : List Instr} {c d : State} {t : ℕ} (h : Reach w P c t d) :
    ∀ t₂, run w P (t + t₂) c = run w P t₂ d := by
  sorry

theorem core (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n A : ℕ) (hW : 4 ≤ W)
    (hN : A4C.NamesOK W P) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (v : Bool) (m' : Int → BitVec W),
      EndStatement.exec P t pc m = some (v, m') →
      ∀ s : State, s.pc = tgt (S sh c') P.length pc → Regs W n A s.mem → Inv W m s.mem →
      ∃ t' ≤ 17 * t, ∃ d : State, Reach (2 * W) (prog sh c' P) s t' d ∧
        d.pc = S sh c' + 17 * P.length + (if v then 3 else 0) ∧ Regs W n A d.mem ∧ Inv W m' d.mem := by
  sorry

/-! ## `A4AFrame.lean` (writer A2) -/

theorem zero (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (w : ℕ) (he : 1 ≤ sh.e)
    (f : Fin (sh.L 0) → ℤ) :
    ∃ t, Halted w (prog sh c' P) (run w (prog sh c' P) t ⟨0, initMem w 0 (sh.L 0) f⟩) ∧
      (run w (prog sh c' P) t ⟨0, initMem w 0 (sh.L 0) f⟩).mem 0 = 0 := by
  sorry

theorem solve (sh : Shape) (c' : ℕ) (P : List EndStatement.Instr) (W n : ℕ) (hc' : 1 ≤ c')
    (hWdef : W = c' * Nat.clog 2 (n + 2)) (hW : 4 ≤ W) (hN : A4C.NamesOK W P) (hn : 1 ≤ n)
    (he : 1 ≤ sh.e ∧ sh.e ≤ 2) (hj : 32 ≤ 2 ^ sh.j ∧ sh.α + 2 ≤ 2 ^ sh.j)
    (hg : ∀ g, sh.out = some g → 1 ≤ g ∧ g ≤ 2)
    (hfix : sh.fix = true → sh.L n = 2 * (n * n) ∧ sh.out = some 2)
    (hsz : 2 ^ sh.j * (n * n) + 32 + sh.L n + sh.M n < 2 ^ (W - 1))
    (f : Fin (sh.L n) → ℤ)
    (hpres : sh.fix = true → ∀ i (h : i < sh.L n), i < n * n → f ⟨i, h⟩ = 0 ∨ f ⟨i, h⟩ = 1)
    (inp : List ℤ) (hinp : inp.length = sh.L n ∧ ∀ i < sh.L n, inp.getD i 0 = fixF sh n f i)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 17 * t + overhead sh n,
      Halted (2 * W) (prog sh c' P) (run (2 * W) (prog sh c' P) t' ⟨0, initMem (2 * W) n (sh.L n) f⟩) ∧
      OutOK sh W n v m' (run (2 * W) (prog sh c' P) t' ⟨0, initMem (2 * W) n (sh.L n) f⟩).mem := by
  sorry

/-! ## `A4ATime.lean` (writer A3) -/

theorem size_all (j α : ℕ) (hα : α + 2 ≤ 2 ^ j) (c' : ℕ) (hc : j + 8 ≤ c') (n : ℕ) :
    2 ^ j * (n * n) + 32 + α * (n * n) + 2 * (n * n) < 2 ^ (c' * Nat.clog 2 (n + 2) - 1) := by
  sorry

theorem names_all (P : List EndStatement.Instr) :
    ∃ c0 : ℕ, ∀ c' ≥ c0, ∀ n : ℕ, A4C.NamesOK (c' * Nat.clog 2 (n + 2)) P := by
  sorry

end A4A
