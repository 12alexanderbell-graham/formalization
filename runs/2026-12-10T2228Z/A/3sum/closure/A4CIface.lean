import Closure.A4CProg

/-!
# A4, reader C: the interfaces of the closure, as stubs (run 2026-12-10T2228Z)

Every statement here is proved, with exactly this statement, in the file named above it; this stub file
only lets the writers work in parallel. It is NOT part of the closure chain (no closure module imports it
at the end).
-/

namespace A4C

open Reader3SC Filter

/-! ## `A4CCore.lean` (writer 1) -/

theorem reach_trans {w n : ℕ} {P : List (Instr R)} {inp : ℕ → ℕ} {c d e : Config R} {t₁ t₂ : ℕ}
    (h₁ : Reach w n P inp c t₁ d) (h₂ : Reach w n P inp d t₂ e) : Reach w n P inp c (t₁ + t₂) e := by
  sorry

theorem reach_runs {w n : ℕ} {P : List (Instr R)} {inp : ℕ → ℕ} {c d e : Config R} {t₁ t₂ : ℕ}
    (h₁ : Reach w n P inp c t₁ d) (h₂ : Runs w n P inp d t₂ e) : Runs w n P inp c (t₁ + t₂) e := by
  sorry

/-- The body simulates Anthropic's run, at most 10 steps per step. -/
theorem core (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W) (hN : NamesOK W P)
    (inp : ℕ → ℕ) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (v : Bool) (m' : Int → BitVec W),
      EndStatement.exec P t pc m = some (v, m') →
      ∀ c : Config R, c.pc = tgt (S sh) P.length pc → c.regs 0 = 0 → Inv W m c.mem →
      ∃ t' ≤ 10 * t, ∃ d : Config R, Reach W n (prog sh P) inp c t' d ∧
        d.pc = S sh + 10 * P.length + (if v then 3 else 0) ∧ d.regs 0 = 0 ∧ Inv W m' d.mem ∧
        d.out = c.out := by
  sorry

/-! ## `A4CFrame.lean` (writer 2) -/

/-- Setup, body and exits together: Anthropic's run `hex` on the input `inp` becomes a halting run of the
compiled program on reader C's tape `cells` (APSP: `fixCells` zeroes the weights of absent edges, as
Anthropic's input does). -/
theorem solve (sh : Shape) (P : List EndStatement.Instr) (W n : ℕ) (hW : 2 ≤ W) (hN : NamesOK W P)
    (hfix : sh.fix = true → sh.L n = 2 * (n * n))
    (hsz : n + 2 + sh.L n + sh.M n + n * n < 2 ^ (W - 1))
    (cells : ℕ → ℤ) (hpres : sh.fix = true → ∀ i < n * n, cells i = 0 ∨ cells i = 1) (inp : List Int) (hlen : inp.length = sh.L n)
    (hinp : ∀ i < sh.L n, inp.getD i 0 = fixCells sh n cells i)
    (t : ℕ) (v : Bool) (m' : Int → BitVec W)
    (hex : EndStatement.exec P t 0 (EndStatement.loadWords W ((n : Int) :: inp)) = some (v, m')) :
    ∃ t' ≤ 10 * t + overhead sh n, ∃ d : Config R,
      Runs W n (prog sh P) (tapeOf W cells) (initConfig R) t' d ∧ d.out = expectedOut sh W n v m' := by
  sorry

/-! ## `A4CTime.lean` (writer 3) -/

theorem bigO_real (T : ℕ → ℕ) (r : ℚ) (hr : 0 ≤ r) (h : EndStatement.BigO T r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ 2, (T n : ℝ) ≤ K * (n : ℝ) ^ (r : ℝ) := by
  sorry

theorem log2_le_clog (n : ℕ) : Nat.log2 n + 1 ≤ Nat.clog 2 (n + 2) := by
  sorry

/-- Words grow faster than any quadratic: with `c ≥ 3`, eventually `A (n+1)² + A < 2^(W-1)`. -/
theorem eventually_size (c : ℕ) (hc : 3 ≤ c) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n + 1) ^ 2 + A < 2 ^ (c * Nat.clog 2 (n + 2) - 1) := by
  sorry

theorem namesOK_eventually (P : List EndStatement.Instr) (c : ℕ) (hc : 1 ≤ c) :
    ∀ᶠ n : ℕ in atTop, NamesOK (c * Nat.clog 2 (n + 2)) P := by
  sorry

theorem decodeInt_toNat (W : ℕ) (hW : 1 ≤ W) (x : BitVec W) : decodeInt W x.toNat = x.toInt := by
  sorry

theorem natAbs_le_ceil (ν : ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (h : |(x : ℝ)| ≤ (n : ℝ) ^ ν) :
    x.natAbs ≤ n ^ ⌈ν⌉₊ := by
  sorry

theorem pow_le_rpow (e : ℕ) (r : ℝ) (her : (e : ℝ) ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ e ≤ (n : ℝ) ^ r := by
  sorry

end A4C
