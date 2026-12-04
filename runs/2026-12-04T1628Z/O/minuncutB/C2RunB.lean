import Closure.MinUncut2CNFRunA

/-!
# O155 reader B, graph-to-2CNF converter: header, table bits, rows (valid inputs)
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncut2CNF

theorem bits_len_le {a n : ℕ} (h : a ≤ n) : a.bits.length ≤ n.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h

def bv : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (bv l)

theorem bv_bits (n : ℕ) : bv n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bv]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [bv, ih]

theorem bits_eq_iff (a b : ℕ) : a.bits = b.bits ↔ a = b :=
  ⟨fun h => by rw [← bv_bits a, ← bv_bits b, h], fun h => h ▸ rfl⟩

/-! ## Header: reader B's `encNat n` -/

theorem header_run (s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ (bs rest B H : List Bool) (f : ℕ),
    ∃ f', f + 10 * (bs.length + B.length) + 10 ≤ f' ∧
      Reach (.run .h ![(bs.flatMap fun b => [b, b]) ++ true :: false :: rest, B, [], rep f, s4, s5, s6, s7, s8, H,
          s10, s11])
        (.run .rv ![rest, bs.reverse ++ B, [], rep f', s4, s5, s6, s7, s8, bs.reverse ++ H, s10, s11])
  | [], rest, B, H, f => by
    refine ⟨f + 10 * B.length + 10 + 10 * B.length + 10, by simp; omega, ?_⟩
    refine Reach.trans (b := .run (.r1 (.h2 true)) ![false :: rest, B, [], rep f, s4, s5, s6, s7, s8, H, s10, s11])
      (by cq) ?_
    refine (refill (.h2 true) _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine Reach.trans (b := .run (.r1 .rv) ![rest, B, [], rep (f + 10 * B.length + 10), s4, s5, s6, s7, s8, H,
      s10, s11]) (by cq) ?_
    exact refill .rv rest B s4 s5 s6 s7 s8 H s10 s11 (f + 10 * B.length + 10)
  | b :: bs, rest, B, H, f => by
    obtain ⟨f', hf', h⟩ := header_run s4 s5 s6 s7 s8 s10 s11 bs rest (b :: B) (b :: H)
      (f + 10 * B.length + 10 + 10 * (b :: B).length + 10)
    refine ⟨f', by simp at hf' ⊢; omega, ?_⟩
    refine Reach.trans (b := .run (.r1 (.h2 b)) ![b :: ((bs.flatMap fun b => [b, b]) ++ true :: false :: rest), B,
      [], rep f, s4, s5, s6, s7, s8, H, s10, s11]) (by cq) ?_
    refine (refill (.h2 b) _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine Reach.trans (b := .run (.r1 .h) ![(bs.flatMap fun b => [b, b]) ++ true :: false :: rest, b :: B,
      [], rep (f + 10 * B.length + 10), s4, s5, s6, s7, s8, b :: H, s10, s11]) (by cases b <;> cq) ?_
    refine (refill .h _ _ _ _ _ _ _ _ _ _ _).trans ?_
    convert h using 3
    all_goals first | rfl | (simp; done) | (simp; ring) | (simp; omega) | ring | omega | (trace_state; simp)

theorem rv_run (s0 s1 s2 s3 s4 s5 s6 s8 s10 s11 : List Bool) : ∀ (t x : List Bool),
    Reach (.run .rv ![s0, s1, s2, s3, s4, s5, s6, x, s8, t, s10, s11])
      (.run .z0 ![s0, s1, s2, s3, s4, s5, s6, t.reverse ++ x, s8, [], s10, s11])
  | [], x => by cq
  | b :: t, x => by
    refine Reach.trans (b := .run .rv ![s0, s1, s2, s3, s4, s5, s6, b :: x, s8, t, s10, s11]) (by cq) ?_
    simpa using rv_run s0 s1 s2 s3 s4 s5 s6 s8 s10 s11 t (b :: x)

theorem ck_run (s1 s2 s3 s4 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (t o : List Bool),
    Reach (.run .ck ![t, s1, s2, s3, s4, s5, s6, s7, s8, s9, o, s11])
      (.run (.dr 0) ![[], s1, s2, s3, s4, s5, s6, s7, s8, s9, t.reverse ++ o, s11])
  | [], o => by cq
  | b :: t, o => by
    refine Reach.trans (b := .run .ck ![t, s1, s2, s3, s4, s5, s6, s7, s8, s9, b :: o, s11]) (by cq) ?_
    simpa using ck_run s1 s2 s3 s4 s5 s6 s7 s8 s9 s11 t (b :: o)

/-! ## One table bit, row end, row start -/

section
variable (n : ℕ) (B : List Bool) (hB : B.length = n.bits.length)
include hB

theorem token_run (x : Bool) (i j : ℕ) (hij : i < j) (hjn : j < n) (rest o : List Bool) (f : ℕ) :
    ∃ f', f + 4 * B.length + 4 ≤ f' ∧
      Reach (.run .tk ![x :: rest, B, [], rep f, i.bits, j.bits, [], n.bits, [], [], o, []])
        (.run (cNext false (decide ((j + 1).bits = n.bits))) ![rest, B, [], rep f', i.bits, (j + 1).bits, [],
          n.bits, [], [], (if x then edgeOut i.bits j.bits else []).reverse ++ o, []]) := by
  have hi : i.bits.length ≤ B.length := hB ▸ bits_len_le (by omega)
  have hj : j.bits.length ≤ B.length := hB ▸ bits_len_le (by omega)
  have hj1 : (j + 1).bits.length ≤ B.length := hB ▸ bits_len_le (by omega)
  have hinc : StackMachines.incL j.bits = (j + 1).bits := (StackMachines.bits_succ j).symm
  cases x
  · have h1 : Reach (.run .tk ![false :: rest, B, [], rep f, i.bits, j.bits, [], n.bits, [], [], o, []])
        (.run (.r1 .nx) ![rest, B, [], rep f, i.bits, j.bits, [], n.bits, [], [], o, []]) := by cq
    have h2 := refill .nx rest B i.bits j.bits [] n.bits [] [] o [] f
    obtain ⟨f1, hf1, h3⟩ := incJ_run false rest B [] i.bits n.bits [] [] o [] j.bits 0 (f + 10 * B.length + 10)
      (by omega)
    rw [hinc] at h3
    obtain ⟨f2, hf2, h4⟩ := compare_run false rest B [] i.bits [] o [] (j + 1).bits n.bits f1 (by omega)
    refine ⟨f2, by omega, ?_⟩
    simpa using h1.trans (h2.trans (h3.trans h4))
  · have h1 : Reach (.run .tk ![true :: rest, B, [], rep f, i.bits, j.bits, [], n.bits, [], [], o, []])
        (.run (.r1 .ed) ![rest, B, [], rep f, i.bits, j.bits, [], n.bits, [], [], true :: o, []]) := by cq
    have h2 := refill .ed rest B i.bits j.bits [] n.bits [] [] (true :: o) [] f
    have h3 := emit_run rest B [] n.bits [] [] [] i.bits j.bits o (f + 10 * B.length + 10) (by omega)
    obtain ⟨f1, hf1, h4⟩ := incJ_run false rest B [] i.bits n.bits [] [] ((edgeOut i.bits j.bits).reverse ++ o) []
      j.bits 0 (f + 10 * B.length + 10 - 2 * (i.bits.length + 1) - 2 * (j.bits.length + 1)) (by omega)
    rw [hinc] at h4
    obtain ⟨f2, hf2, h5⟩ := compare_run false rest B [] i.bits [] ((edgeOut i.bits j.bits).reverse ++ o) []
      (j + 1).bits n.bits f1 (by omega)
    refine ⟨f2, by omega, ?_⟩
    simpa using h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Row end: increment `I`, copy it to `J` (then the row start of the next row). -/
theorem rowend_run (i : ℕ) (hi : i + 1 < n) (rest o : List Bool) (f : ℕ) (hf : 2 * B.length + 2 ≤ f) :
    ∃ f', f ≤ f' + 2 * B.length + 2 ∧
      Reach (.run .iIF ![rest, B, [], rep f, i.bits, n.bits, [], n.bits, [], [], o, []])
        (.run (.jF true) ![rest, B, [], rep f', (i + 1).bits, (i + 1).bits, [], n.bits, [], [], o, []]) := by
  have h0 : i.bits.length ≤ B.length := hB ▸ bits_len_le (by omega)
  have h1 : (i + 1).bits.length ≤ B.length := hB ▸ bits_len_le (by omega)
  obtain ⟨f1, hf1, ha⟩ := incI_run rest B [] n.bits n.bits [] [] o [] i.bits 0 f (by omega)
  rw [← StackMachines.bits_succ] at ha
  have hb := copy_run rest B [] n.bits [] [] o [] n.bits (i + 1).bits f1 (by omega)
  refine ⟨f1 - ((i + 1).bits.length + 1), by omega, ?_⟩
  simpa using ha.trans hb

/-- Row start: increment `J` (from `i` to `i + 1`) and compare with `n`. -/
theorem rowstart_run (i : ℕ) (hi : i < n) (rest o : List Bool) (f : ℕ) (hf : 2 * B.length + 2 ≤ f) :
    ∃ f', f ≤ f' + 2 * B.length + 2 ∧
      Reach (.run (.jF true) ![rest, B, [], rep f, i.bits, i.bits, [], n.bits, [], [], o, []])
        (.run (cNext true (decide ((i + 1).bits = n.bits))) ![rest, B, [], rep f', i.bits, (i + 1).bits, [],
          n.bits, [], [], o, []]) := by
  have h0 : i.bits.length ≤ B.length := hB ▸ bits_len_le (by omega)
  have h1 : (i + 1).bits.length ≤ B.length := hB ▸ bits_len_le (by omega)
  obtain ⟨f1, hf1, ha⟩ := incJ_run true rest B [] i.bits n.bits [] [] o [] i.bits 0 f (by omega)
  rw [← StackMachines.bits_succ] at ha
  obtain ⟨f2, hf2, hb⟩ := compare_run true rest B [] i.bits [] o [] (i + 1).bits n.bits f1 (by omega)
  exact ⟨f2, by omega, by simpa using ha.trans hb⟩

end

end MinUncut2CNF
