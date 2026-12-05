import Readings.ugames

/-!
# O155 reader B, Unique Games readings: the fixed interfaces of the output converter (run 2026-12-05T0028Z)

The frozen reduction writes `gameBits g`: unary words (`encodeWord n = true^n false`). Reader B's readings want
binary words (`ReaderB.encNat`). The converter is `ub 0 ∘ F`, where `F` is a finite-state transducer from
`gameBits g` to a *pair stream* and `ub 0` decodes the pair stream:

* `[true, true]`  : one tick of the current count;
* `[true, false]` : end of the current count: write `ReaderB.encNat count`, reset the count to `0`;
* `[false, b]`    : write the literal bit `b`.

`tk n` is a count of `n` ticks closed by the separator, `lits x` writes `x` literally.
-/

namespace UGB

/-- The pair-stream decoder (the function of the counting machine `UBMachine`). -/
def ub : ℕ → List Bool → List Bool
  | m, true :: true :: w => ub (m + 1) w
  | m, true :: false :: w => ReaderB.encNat m ++ ub 0 w
  | m, false :: b :: w => b :: ub m w
  | _, _ => []

/-- `n` ticks and the separator. -/
def tk : ℕ → List Bool
  | 0 => [true, false]
  | n + 1 => true :: true :: tk n

/-- Literal bits. -/
def lits (x : List Bool) : List Bool := x.flatMap fun b => [false, b]

theorem ub_tk_aux : ∀ (n m : ℕ) (w : List Bool), ub m (tk n ++ w) = ReaderB.encNat (m + n) ++ ub 0 w
  | 0, m, w => by simp [tk, ub]
  | n + 1, m, w => by
    simp only [tk, List.cons_append, ub]
    rw [ub_tk_aux n (m + 1) w]
    congr 2
    omega

theorem ub_tk (n : ℕ) (w : List Bool) : ub 0 (tk n ++ w) = ReaderB.encNat n ++ ub 0 w := by
  simpa using ub_tk_aux n 0 w

theorem ub_lits (m : ℕ) : ∀ (x w : List Bool), ub m (lits x ++ w) = x ++ ub m w
  | [], w => by simp [lits]
  | b :: x, w => by
    simp only [lits, List.flatMap_cons, List.cons_append, List.nil_append, ub]
    have := ub_lits m x w
    simp only [lits] at this
    rw [this]

theorem ub_nil (m : ℕ) : ub m [] = [] := by simp [ub]

end UGB
