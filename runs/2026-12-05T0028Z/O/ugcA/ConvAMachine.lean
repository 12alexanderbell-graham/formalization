import Closure.UGAIface

/-!
# O155 reader A: the pair-stream decoder `UGA.ubA 0` is a polynomial-time TM2 computation (run 2026-12-05T0028Z)

Copy of `UGB.ubComp` (`runs/2026-12-05T0028Z/O/ugcB/UBMachine.lean`) whose emission writes reader A's numbers
(`ReaderA.encNat m = (bits).flatMap ([true, ·]) ++ [false]`) instead of reader B's. Pairs: `[true, true]` tick,
`[true, false]` write the count and reset it, `[false, b]` write `b`. Time `2|w|² + 11|w| + 6`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGA

open UGB (tk lits)

/-- The pair-stream decoder writing reader A's numbers. -/
def ubA : ℕ → List Bool → List Bool
  | m, true :: true :: w => ubA (m + 1) w
  | m, true :: false :: w => ReaderA.encNat m ++ ubA 0 w
  | m, false :: b :: w => b :: ubA m w
  | _, _ => []

theorem ubA_tk_aux : ∀ (n m : ℕ) (w : List Bool), ubA m (tk n ++ w) = ReaderA.encNat (m + n) ++ ubA 0 w
  | 0, m, w => by simp [UGB.tk, ubA]
  | n + 1, m, w => by
    simp only [UGB.tk, List.cons_append, ubA]
    rw [ubA_tk_aux n (m + 1) w]
    congr 2
    omega

theorem ubA_tk (n : ℕ) (w : List Bool) : ubA 0 (tk n ++ w) = ReaderA.encNat n ++ ubA 0 w := by
  simpa using ubA_tk_aux n 0 w

theorem ubA_lits (m : ℕ) : ∀ (x w : List Bool), ubA m (lits x ++ w) = x ++ ubA m w
  | [], w => by simp [UGB.lits]
  | b :: x, w => by
    simp only [UGB.lits, List.flatMap_cons, List.cons_append, List.nil_append, ubA]
    have := ubA_lits m x w
    simp only [UGB.lits] at this
    rw [this]

theorem ubA_nil (m : ℕ) : ubA m [] = [] := by simp [ubA]


inductive UBAQ | rdA | rdB (t : Bool) | inc | rest | em | dr | fl
  deriving DecidableEq, Fintype

@[simp] def nilA5 : Fin 5 → List Bool := ![[], [], [], [], []]

@[simp] def ubASpec : Spec (Fin 5) UBAQ where
  rd q := match q with
    | .rdA => some 0
    | .rdB _ => some 0
    | .inc => some 2
    | .rest => some 3
    | .em => some 2
    | .dr => some 2
    | .fl => some 1
  δ q o := match q, o with
    | .rdA, none => some (.dr, nilA5)
    | .rdA, some t => some (.rdB t, nilA5)
    | .rdB _, none => some (.dr, nilA5)
    | .rdB true, some true => some (.inc, nilA5)
    | .rdB true, some false => some (.em, nilA5)
    | .rdB false, some b => some (.rdA, ![[], [b], [], [], []])
    | .inc, some true => some (.inc, ![[], [], [], [false], []])
    | .inc, _ => some (.rest, ![[], [], [true], [], []])
    | .rest, some b => some (.rest, ![[], [], [b], [], []])
    | .rest, none => some (.rdA, nilA5)
    | .em, some b => some (.em, ![[], [b, true], [], [], []])
    | .em, none => some (.rdA, ![[], [false], [], [], []])
    | .dr, some _ => some (.dr, nilA5)
    | .dr, none => some (.fl, nilA5)
    | .fl, some b => some (.fl, ![[], [], [], [], [b]])
    | .fl, none => none

theorem inc_pop : ∀ (j : ℕ) (a b r t e : List Bool),
    Runs ubASpec (.run .inc ![a, b, List.replicate j true ++ r, t, e])
      (.run .inc ![a, b, r, List.replicate j false ++ t, e]) j
  | 0, a, b, r, t, e => by simpa using Runs.refl ubASpec _
  | j + 1, a, b, r, t, e => by
    have h1 : Runs ubASpec (.run .inc ![a, b, List.replicate (j + 1) true ++ r, t, e])
        (.run .inc ![a, b, List.replicate j true ++ r, false :: t, e]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a b r (false :: t) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem rest_push : ∀ (j : ℕ) (a b c e : List Bool),
    Runs ubASpec (.run .rest ![a, b, c, List.replicate j false, e])
      (.run .rdA ![a, b, List.replicate j false ++ c, [], e]) (j + 1)
  | 0, a, b, c, e => by
    sm_step
  | j + 1, a, b, c, e => by
    have h1 : Runs ubASpec (.run .rest ![a, b, c, List.replicate (j + 1) false, e])
        (.run .rest ![a, b, false :: c, List.replicate j false, e]) 1 := by
      sm_step
    have := h1.trans (rest_push j a b (false :: c) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_runs (a b e : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs ubASpec (.run .inc ![a, b, Nat.bits m, [], e])
      (.run .rdA ![a, b, Nat.bits (m + 1), [], e]) t := by
  obtain ⟨j, r, hc, hr⟩ := StackMachines.split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := StackMachines.bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [StackMachines.bits_succ, hc, StackMachines.incL_ones]
  have h1 := inc_pop j a b r [] e
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs ubASpec (.run .inc ![a, b, [], List.replicate j false, e])
        (.run .rest ![a, b, [true], List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b [true] e)⟩
  · have h2 : Runs ubASpec (.run .inc ![a, b, false :: r', List.replicate j false, e])
        (.run .rest ![a, b, true :: r', List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b (true :: r') e)⟩

theorem em_loop : ∀ (a c acc : List Bool),
    Runs ubASpec (.run .em ![a, acc, c, [], []])
      (.run .rdA ![a, ((c.flatMap fun b => [true, b]) ++ [false]).reverse ++ acc, [], [], []])
      (c.length + 1)
  | a, [], acc => by
    sm_step
  | a, b :: c, acc => by
    have h1 : Runs ubASpec (.run .em ![a, acc, b :: c, [], []])
        (.run .em ![a, b :: true :: acc, c, [], []]) 1 := by
      sm_step
    have := h1.trans (em_loop a c (b :: true :: acc))
    simpa [Nat.add_comm, List.reverse_append, List.append_assoc] using this

theorem flatMap_dup_length : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length
  | [] => rfl
  | b :: l => by simp [flatMap_dup_length l]; ring

theorem encNat_length_le (m : ℕ) : (ReaderA.encNat m).length ≤ 2 * m + 2 := by
  have := StackMachines.bits_length_le m
  simp only [ReaderA.encNat, List.length_append, flatMap_dup_length, List.length_cons, List.length_nil]
  omega

theorem em_runs (a acc : List Bool) (m : ℕ) :
    Runs ubASpec (.run .em ![a, acc, Nat.bits m, [], []])
      (.run .rdA ![a, (ReaderA.encNat m).reverse ++ acc, Nat.bits 0, [], []]) ((Nat.bits m).length + 1) := by
  simpa [ReaderA.encNat] using em_loop a (Nat.bits m) acc

theorem ubA_length_le : ∀ (m : ℕ) (w : List Bool), (ubA m w).length ≤ 2 * m + 2 * w.length + 2
  | m, true :: true :: w => by
    have := ubA_length_le (m + 1) w
    simp only [ubA, List.length_cons] at this ⊢; omega
  | m, true :: false :: w => by
    have := ubA_length_le 0 w
    have := encNat_length_le m
    simp only [ubA, List.length_cons, List.length_append] at this ⊢; omega
  | m, false :: b :: w => by
    have := ubA_length_le m w
    simp only [ubA, List.length_cons] at this ⊢; omega
  | m, [] => by simp [ubA]
  | m, [x] => by cases x <;> simp [ubA]

/-- Time bound of the reading phase. -/
def bRead (n m : ℕ) : ℕ := n * (2 * (m + n) + 8) + 2

theorem ubA_read : ∀ (w : List Bool) (m : ℕ) (acc : List Bool), ∃ t ≤ bRead w.length m, ∃ m' ≤ m + w.length,
    Runs ubASpec (.run .rdA ![w, acc, Nat.bits m, [], []])
      (.run .dr ![[], (ubA m w).reverse ++ acc, Nat.bits m', [], []]) t
  | [], m, acc => by
    refine ⟨1, by simp [bRead], m, by simp, Runs.single ?_⟩
    simp [step, popS, ubA]
    try (funext k; fin_cases k <;> simp)
  | [x], m, acc => by
    have h1 : Runs ubASpec (.run .rdA ![[x], acc, Nat.bits m, [], []])
        (.run (.rdB x) ![[], acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubASpec (.run (.rdB x) ![[], acc, Nat.bits m, [], []])
        (.run .dr ![[], acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have e : ubA m [x] = [] := by cases x <;> simp [ubA]
    exact ⟨2, by simp [bRead], m, by simp, by simpa [e] using h1.trans h2⟩
  | false :: b :: w, m, acc => by
    have h1 : Runs ubASpec (.run .rdA ![false :: b :: w, acc, Nat.bits m, [], []])
        (.run (.rdB false) ![b :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubASpec (.run (.rdB false) ![b :: w, acc, Nat.bits m, [], []])
        (.run .rdA ![w, b :: acc, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t, ht, m', hm', h3⟩ := ubA_read w m (b :: acc)
    refine ⟨1 + 1 + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := (h1.trans h2).trans h3
      simpa [ubA] using this
  | true :: true :: w, m, acc => by
    have h1 : Runs ubASpec (.run .rdA ![true :: true :: w, acc, Nat.bits m, [], []])
        (.run (.rdB true) ![true :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubASpec (.run (.rdB true) ![true :: w, acc, Nat.bits m, [], []])
        (.run .inc ![w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t₁, ht₁, h3⟩ := inc_runs w acc [] m
    obtain ⟨t, ht, m', hm', h4⟩ := ubA_read w (m + 1) acc
    refine ⟨1 + 1 + t₁ + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := ((h1.trans h2).trans h3).trans h4
      simpa [ubA] using this
  | true :: false :: w, m, acc => by
    have h1 : Runs ubASpec (.run .rdA ![true :: false :: w, acc, Nat.bits m, [], []])
        (.run (.rdB true) ![false :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubASpec (.run (.rdB true) ![false :: w, acc, Nat.bits m, [], []])
        (.run .em ![w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h3 := em_runs w acc m
    obtain ⟨t, ht, m', hm', h4⟩ := ubA_read w 0 ((ReaderA.encNat m).reverse ++ acc)
    have hb := StackMachines.bits_length_le m
    refine ⟨1 + 1 + ((Nat.bits m).length + 1) + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := ((h1.trans h2).trans h3).trans h4
      simpa [ubA, List.reverse_append, List.append_assoc] using this

theorem dr_loop : ∀ (c acc : List Bool),
    Runs ubASpec (.run .dr ![[], acc, c, [], []]) (.run .fl ![[], acc, [], [], []]) (c.length + 1)
  | [], acc => by
    sm_step
  | b :: c, acc => by
    have h1 : Runs ubASpec (.run .dr ![[], acc, b :: c, [], []]) (.run .dr ![[], acc, c, [], []]) 1 := by
      sm_step
    have := h1.trans (dr_loop c acc)
    simpa [Nat.add_comm] using this

theorem fl_loop : ∀ (z out : List Bool),
    Runs ubASpec (.run .fl ![[], z, [], [], out]) (.done ![[], [], [], [], z.reverse ++ out]) (z.length + 1)
  | [], out => by
    sm_step
  | b :: z, out => by
    have h1 : Runs ubASpec (.run .fl ![[], b :: z, [], [], out]) (.run .fl ![[], z, [], [], b :: out]) 1 := by
      sm_step
    have := h1.trans (fl_loop z (b :: out))
    simpa [Nat.add_comm] using this

/-- **The pair-stream decoder `ub 0` is a polynomial-time TM2 computation.** -/
noncomputable def ubAComp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (ubA 0) :=
  computable ubASpec .rdA 0 4 (ubA 0) (2 * Polynomial.X ^ 2 + 11 * Polynomial.X + 6) fun w => by
    obtain ⟨t, ht, m', hm', h1⟩ := ubA_read w 0 []
    have h2 := dr_loop (Nat.bits m') ((ubA 0 w).reverse ++ [])
    have h3 := fl_loop ((ubA 0 w).reverse ++ []) []
    refine ⟨t + ((Nat.bits m').length + 1) + (((ubA 0 w).reverse ++ []).length + 1), ?_, ?_⟩
    · have := ubA_length_le 0 w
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

theorem ubAComp_fin : ∀ k, Finite (ubAComp.tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)

end UGA

#print axioms UGA.ubAComp
#print axioms UGA.ubAComp_fin
