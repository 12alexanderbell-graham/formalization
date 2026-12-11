import Closure.A4AProg

/-!
# A4, reader A: size and name bounds (run 2026-12-10T2228Z, writer A3)

With `L = ⌈log₂ (n + 2)⌉ ≥ 1` we have `n + 2 ≤ 2^L`, so `n² + 1 ≤ 4^L`; with `c' ≥ j + 8` the scratch layout fits in
`2^(c'L - 1)`. Every name written in `P` fits once `c'` exceeds the largest `|name|` plus one.
-/

namespace A4A

open Reader3SA

theorem sq_lt_pow (n : ℕ) : n * n < 2 ^ (2 * Nat.clog 2 (n + 2)) := by
  have h : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have h' : n < 2 ^ Nat.clog 2 (n + 2) := by omega
  rw [pow_mul', sq]
  exact Nat.mul_lt_mul'' h' h'

theorem size_all (j α : ℕ) (hα : α + 2 ≤ 2 ^ j) (c' : ℕ) (hc : j + 8 ≤ c') (n : ℕ) :
    2 ^ j * (n * n) + 32 + α * (n * n) + 2 * (n * n) < 2 ^ (c' * Nat.clog 2 (n + 2) - 1) := by
  have hX := sq_lt_pow n
  have hℓ1 := A4C.clog_pos n
  set ℓ := Nat.clog 2 (n + 2) with hℓ
  set X := n * n
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hα
    · exact h
  set E := j + 2 * ℓ with hE
  have hAY : 2 ^ j * 2 ^ (2 * ℓ) = 2 ^ E := by rw [← pow_add]
  have h1 : (α + 2) * X ≤ 2 ^ j * X := Nat.mul_le_mul_right X hα
  have h2 : 2 ^ j * (X + 1) ≤ 2 ^ j * 2 ^ (2 * ℓ) := Nat.mul_le_mul_left _ hX
  have h3 : 2 ^ 3 ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (E + 3) ≤ 2 ^ (c' * ℓ - 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have a1 : (j + 8) * ℓ ≤ c' * ℓ := Nat.mul_le_mul_right ℓ hc
    have a2 : j * 1 ≤ j * ℓ := Nat.mul_le_mul_left j hℓ1
    rw [add_mul] at a1
    omega
  have h5 : 2 ^ (E + 3) = 8 * 2 ^ E := by rw [pow_add]; ring
  have h6 : (α + 2) * X = α * X + 2 * X := by ring
  have h7 : 2 ^ j * (X + 1) = 2 ^ j * X + 2 ^ j := by ring
  have h8 : 2 ≤ 2 ^ j := by omega
  omega

theorem names_all (P : List EndStatement.Instr) :
    ∃ c0 : ℕ, ∀ c' ≥ c0, ∀ n : ℕ, A4C.NamesOK (c' * Nat.clog 2 (n + 2)) P := by
  refine ⟨((P.flatMap A4C.names).map Int.natAbs).sum + 2, ?_⟩
  intro c' hc n ins hins i hi
  set M := ((P.flatMap A4C.names).map Int.natAbs).sum
  have hM : i.natAbs ≤ M :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨ins, hins, hi⟩))
  have hℓ1 := A4C.clog_pos n
  set ℓ := Nat.clog 2 (n + 2)
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M ≤ 2 ^ (c' * ℓ - 1) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have := Nat.mul_le_mul_left c' hℓ1
    omega
  have h4 : i.natAbs < 2 ^ (c' * ℓ - 1) := by omega
  have h5 : ((i.natAbs : ℕ) : ℤ) < (2 : ℤ) ^ (c' * ℓ - 1) := by exact_mod_cast h4
  rw [Int.natCast_natAbs] at h5
  have h6 := abs_lt.mp h5
  exact ⟨h6.1.le, h6.2⟩

end A4A

#print axioms A4A.sq_lt_pow
#print axioms A4A.size_all
#print axioms A4A.names_all
