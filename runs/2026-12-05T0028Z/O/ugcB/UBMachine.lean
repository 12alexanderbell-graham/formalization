import Closure.UGBDef
import Closure.StackMachines

/-!
# The pair-stream decoder `UGB.ub 0` is a polynomial-time TM2 computation (run 2026-12-05T0028Z)

Stack machine (`StackMachine.Spec`, stacks `Fin 5`): 0 input, 1 accumulator (output so far, reversed),
2 binary counter (`Nat.bits m`, least significant bit on top), 3 increment scratch, 4 output.
Pairs are read from the input: `[true, true]` increments the counter (as `StackMachines.countHeader`),
`[true, false]` pops the counter writing `b, b` per bit and then `true, false` (that is `encNat m`; the
counter is left at `0`), `[false, b]` writes `b`. At the end of the input (or an odd trailing bit) the
counter is drained and the accumulator is flushed onto the output stack. Time `2|w|² + 11|w| + 6`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGB

inductive UBQ | rdA | rdB (t : Bool) | inc | rest | em | dr | fl
  deriving DecidableEq, Fintype

@[simp] def nil5 : Fin 5 → List Bool := ![[], [], [], [], []]

@[simp] def ubSpec : Spec (Fin 5) UBQ where
  rd q := match q with
    | .rdA => some 0
    | .rdB _ => some 0
    | .inc => some 2
    | .rest => some 3
    | .em => some 2
    | .dr => some 2
    | .fl => some 1
  δ q o := match q, o with
    | .rdA, none => some (.dr, nil5)
    | .rdA, some t => some (.rdB t, nil5)
    | .rdB _, none => some (.dr, nil5)
    | .rdB true, some true => some (.inc, nil5)
    | .rdB true, some false => some (.em, nil5)
    | .rdB false, some b => some (.rdA, ![[], [b], [], [], []])
    | .inc, some true => some (.inc, ![[], [], [], [false], []])
    | .inc, _ => some (.rest, ![[], [], [true], [], []])
    | .rest, some b => some (.rest, ![[], [], [b], [], []])
    | .rest, none => some (.rdA, nil5)
    | .em, some b => some (.em, ![[], [b, b], [], [], []])
    | .em, none => some (.rdA, ![[], [false, true], [], [], []])
    | .dr, some _ => some (.dr, nil5)
    | .dr, none => some (.fl, nil5)
    | .fl, some b => some (.fl, ![[], [], [], [], [b]])
    | .fl, none => none

theorem inc_pop : ∀ (j : ℕ) (a b r t e : List Bool),
    Runs ubSpec (.run .inc ![a, b, List.replicate j true ++ r, t, e])
      (.run .inc ![a, b, r, List.replicate j false ++ t, e]) j
  | 0, a, b, r, t, e => by simpa using Runs.refl ubSpec _
  | j + 1, a, b, r, t, e => by
    have h1 : Runs ubSpec (.run .inc ![a, b, List.replicate (j + 1) true ++ r, t, e])
        (.run .inc ![a, b, List.replicate j true ++ r, false :: t, e]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a b r (false :: t) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem rest_push : ∀ (j : ℕ) (a b c e : List Bool),
    Runs ubSpec (.run .rest ![a, b, c, List.replicate j false, e])
      (.run .rdA ![a, b, List.replicate j false ++ c, [], e]) (j + 1)
  | 0, a, b, c, e => by
    sm_step
  | j + 1, a, b, c, e => by
    have h1 : Runs ubSpec (.run .rest ![a, b, c, List.replicate (j + 1) false, e])
        (.run .rest ![a, b, false :: c, List.replicate j false, e]) 1 := by
      sm_step
    have := h1.trans (rest_push j a b (false :: c) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_runs (a b e : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs ubSpec (.run .inc ![a, b, Nat.bits m, [], e])
      (.run .rdA ![a, b, Nat.bits (m + 1), [], e]) t := by
  obtain ⟨j, r, hc, hr⟩ := StackMachines.split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := StackMachines.bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [StackMachines.bits_succ, hc, StackMachines.incL_ones]
  have h1 := inc_pop j a b r [] e
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs ubSpec (.run .inc ![a, b, [], List.replicate j false, e])
        (.run .rest ![a, b, [true], List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b [true] e)⟩
  · have h2 : Runs ubSpec (.run .inc ![a, b, false :: r', List.replicate j false, e])
        (.run .rest ![a, b, true :: r', List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b (true :: r') e)⟩

theorem em_loop : ∀ (a c acc : List Bool),
    Runs ubSpec (.run .em ![a, acc, c, [], []])
      (.run .rdA ![a, ((c.flatMap fun b => [b, b]) ++ [true, false]).reverse ++ acc, [], [], []])
      (c.length + 1)
  | a, [], acc => by
    sm_step
  | a, b :: c, acc => by
    have h1 : Runs ubSpec (.run .em ![a, acc, b :: c, [], []])
        (.run .em ![a, b :: b :: acc, c, [], []]) 1 := by
      sm_step
    have := h1.trans (em_loop a c (b :: b :: acc))
    simpa [Nat.add_comm, List.reverse_append, List.append_assoc] using this

theorem flatMap_dup_length : ∀ l : List Bool, (l.flatMap fun b => [b, b]).length = 2 * l.length
  | [] => rfl
  | b :: l => by simp [flatMap_dup_length l]; ring

theorem encNat_length_le (m : ℕ) : (ReaderB.encNat m).length ≤ 2 * m + 2 := by
  have := StackMachines.bits_length_le m
  simp only [ReaderB.encNat, List.length_append, flatMap_dup_length, List.length_cons, List.length_nil]
  omega

theorem em_runs (a acc : List Bool) (m : ℕ) :
    Runs ubSpec (.run .em ![a, acc, Nat.bits m, [], []])
      (.run .rdA ![a, (ReaderB.encNat m).reverse ++ acc, Nat.bits 0, [], []]) ((Nat.bits m).length + 1) := by
  simpa [ReaderB.encNat] using em_loop a (Nat.bits m) acc

theorem ub_length_le : ∀ (m : ℕ) (w : List Bool), (ub m w).length ≤ 2 * m + 2 * w.length + 2
  | m, true :: true :: w => by
    have := ub_length_le (m + 1) w
    simp only [ub, List.length_cons] at this ⊢; omega
  | m, true :: false :: w => by
    have := ub_length_le 0 w
    have := encNat_length_le m
    simp only [ub, List.length_cons, List.length_append] at this ⊢; omega
  | m, false :: b :: w => by
    have := ub_length_le m w
    simp only [ub, List.length_cons] at this ⊢; omega
  | m, [] => by simp [ub]
  | m, [x] => by cases x <;> simp [ub]

/-- Time bound of the reading phase. -/
def bRead (n m : ℕ) : ℕ := n * (2 * (m + n) + 8) + 2

theorem ub_read : ∀ (w : List Bool) (m : ℕ) (acc : List Bool), ∃ t ≤ bRead w.length m, ∃ m' ≤ m + w.length,
    Runs ubSpec (.run .rdA ![w, acc, Nat.bits m, [], []])
      (.run .dr ![[], (ub m w).reverse ++ acc, Nat.bits m', [], []]) t
  | [], m, acc => by
    refine ⟨1, by simp [bRead], m, by simp, Runs.single ?_⟩
    simp [step, popS, ub]
    try (funext k; fin_cases k <;> simp)
  | [x], m, acc => by
    have h1 : Runs ubSpec (.run .rdA ![[x], acc, Nat.bits m, [], []])
        (.run (.rdB x) ![[], acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubSpec (.run (.rdB x) ![[], acc, Nat.bits m, [], []])
        (.run .dr ![[], acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have e : ub m [x] = [] := by cases x <;> simp [ub]
    exact ⟨2, by simp [bRead], m, by simp, by simpa [e] using h1.trans h2⟩
  | false :: b :: w, m, acc => by
    have h1 : Runs ubSpec (.run .rdA ![false :: b :: w, acc, Nat.bits m, [], []])
        (.run (.rdB false) ![b :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubSpec (.run (.rdB false) ![b :: w, acc, Nat.bits m, [], []])
        (.run .rdA ![w, b :: acc, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t, ht, m', hm', h3⟩ := ub_read w m (b :: acc)
    refine ⟨1 + 1 + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := (h1.trans h2).trans h3
      simpa [ub] using this
  | true :: true :: w, m, acc => by
    have h1 : Runs ubSpec (.run .rdA ![true :: true :: w, acc, Nat.bits m, [], []])
        (.run (.rdB true) ![true :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubSpec (.run (.rdB true) ![true :: w, acc, Nat.bits m, [], []])
        (.run .inc ![w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t₁, ht₁, h3⟩ := inc_runs w acc [] m
    obtain ⟨t, ht, m', hm', h4⟩ := ub_read w (m + 1) acc
    refine ⟨1 + 1 + t₁ + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := ((h1.trans h2).trans h3).trans h4
      simpa [ub] using this
  | true :: false :: w, m, acc => by
    have h1 : Runs ubSpec (.run .rdA ![true :: false :: w, acc, Nat.bits m, [], []])
        (.run (.rdB true) ![false :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubSpec (.run (.rdB true) ![false :: w, acc, Nat.bits m, [], []])
        (.run .em ![w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h3 := em_runs w acc m
    obtain ⟨t, ht, m', hm', h4⟩ := ub_read w 0 ((ReaderB.encNat m).reverse ++ acc)
    have hb := StackMachines.bits_length_le m
    refine ⟨1 + 1 + ((Nat.bits m).length + 1) + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := ((h1.trans h2).trans h3).trans h4
      simpa [ub, List.reverse_append, List.append_assoc] using this

theorem dr_loop : ∀ (c acc : List Bool),
    Runs ubSpec (.run .dr ![[], acc, c, [], []]) (.run .fl ![[], acc, [], [], []]) (c.length + 1)
  | [], acc => by
    sm_step
  | b :: c, acc => by
    have h1 : Runs ubSpec (.run .dr ![[], acc, b :: c, [], []]) (.run .dr ![[], acc, c, [], []]) 1 := by
      sm_step
    have := h1.trans (dr_loop c acc)
    simpa [Nat.add_comm] using this

theorem fl_loop : ∀ (z out : List Bool),
    Runs ubSpec (.run .fl ![[], z, [], [], out]) (.done ![[], [], [], [], z.reverse ++ out]) (z.length + 1)
  | [], out => by
    sm_step
  | b :: z, out => by
    have h1 : Runs ubSpec (.run .fl ![[], b :: z, [], [], out]) (.run .fl ![[], z, [], [], b :: out]) 1 := by
      sm_step
    have := h1.trans (fl_loop z (b :: out))
    simpa [Nat.add_comm] using this

/-- **The pair-stream decoder `ub 0` is a polynomial-time TM2 computation.** -/
noncomputable def ubComp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (ub 0) :=
  computable ubSpec .rdA 0 4 (ub 0) (2 * Polynomial.X ^ 2 + 11 * Polynomial.X + 6) fun w => by
    obtain ⟨t, ht, m', hm', h1⟩ := ub_read w 0 []
    have h2 := dr_loop (Nat.bits m') ((ub 0 w).reverse ++ [])
    have h3 := fl_loop ((ub 0 w).reverse ++ []) []
    refine ⟨t + ((Nat.bits m').length + 1) + (((ub 0 w).reverse ++ []).length + 1), ?_, ?_⟩
    · have := ub_length_le 0 w
      have := StackMachines.bits_length_le m'
      simp only [bRead, Nat.zero_add] at ht hm'
      simp only [List.length_reverse, List.append_nil, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      nlinarith
    · rw [StackMachines.upd5, StackMachines.upd5']
      have h0 : Nat.bits 0 = [] := Nat.zero_bits
      rw [h0] at h1
      have := (h1.trans h2).trans h3
      simpa only [List.append_nil, List.reverse_reverse] using this

theorem ubComp_fin : ∀ k, Finite (ubComp.tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)

end UGB

#print axioms UGB.ubComp
#print axioms UGB.ubComp_fin
