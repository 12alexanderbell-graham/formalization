import Closure.UGCIface

/-!
# O155 reader C: the pair-stream decoder `UGC.ubC 0` is a polynomial-time TM2 computation (run 2026-12-05T0028Z)

Copy of `UGB.ubComp` (`runs/2026-12-05T0028Z/O/ugcB/UBMachine.lean`) whose emission writes reader C's numbers
(`ReaderC.encNum m = replicate |binDigits m| true ++ false :: binDigits m`, big-endian): the counter (LSB on top) is
moved to the scratch stack with one `true` written per bit, then `false`, then the scratch stack (MSB on top now) is
written out. Pairs: `[true, true]` tick, `[true, false]` write the count and reset it, `[false, b]` write `b`.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UGC

open UGB (tk lits)

/-- The pair-stream decoder writing reader C's numbers. -/
def ubC : ℕ → List Bool → List Bool
  | m, true :: true :: w => ubC (m + 1) w
  | m, true :: false :: w => ReaderC.encNum m ++ ubC 0 w
  | m, false :: b :: w => b :: ubC m w
  | _, _ => []

theorem ubC_tk_aux : ∀ (n m : ℕ) (w : List Bool), ubC m (tk n ++ w) = ReaderC.encNum (m + n) ++ ubC 0 w
  | 0, m, w => by simp [UGB.tk, ubC]
  | n + 1, m, w => by
    simp only [UGB.tk, List.cons_append, ubC]
    rw [ubC_tk_aux n (m + 1) w]
    congr 2
    omega

theorem ubC_tk (n : ℕ) (w : List Bool) : ubC 0 (tk n ++ w) = ReaderC.encNum n ++ ubC 0 w := by
  simpa using ubC_tk_aux n 0 w

theorem ubC_lits (m : ℕ) : ∀ (x w : List Bool), ubC m (lits x ++ w) = x ++ ubC m w
  | [], w => by simp [UGB.lits]
  | b :: x, w => by
    simp only [UGB.lits, List.flatMap_cons, List.cons_append, List.nil_append, ubC]
    have := ubC_lits m x w
    simp only [UGB.lits] at this
    rw [this]

theorem ubC_nil (m : ℕ) : ubC m [] = [] := by simp [ubC]


inductive UBCQ | rdA | rdB (t : Bool) | inc | rest | em | em2 | dr | fl
  deriving DecidableEq, Fintype

@[simp] def nilC5 : Fin 5 → List Bool := ![[], [], [], [], []]

@[simp] def ubCSpec : Spec (Fin 5) UBCQ where
  rd q := match q with
    | .rdA => some 0
    | .rdB _ => some 0
    | .inc => some 2
    | .rest => some 3
    | .em => some 2
    | .em2 => some 3
    | .dr => some 2
    | .fl => some 1
  δ q o := match q, o with
    | .rdA, none => some (.dr, nilC5)
    | .rdA, some t => some (.rdB t, nilC5)
    | .rdB _, none => some (.dr, nilC5)
    | .rdB true, some true => some (.inc, nilC5)
    | .rdB true, some false => some (.em, nilC5)
    | .rdB false, some b => some (.rdA, ![[], [b], [], [], []])
    | .inc, some true => some (.inc, ![[], [], [], [false], []])
    | .inc, _ => some (.rest, ![[], [], [true], [], []])
    | .rest, some b => some (.rest, ![[], [], [b], [], []])
    | .rest, none => some (.rdA, nilC5)
    | .em, some b => some (.em, ![[], [true], [], [b], []])
    | .em, none => some (.em2, ![[], [false], [], [], []])
    | .em2, some b => some (.em2, ![[], [b], [], [], []])
    | .em2, none => some (.rdA, nilC5)
    | .dr, some _ => some (.dr, nilC5)
    | .dr, none => some (.fl, nilC5)
    | .fl, some b => some (.fl, ![[], [], [], [], [b]])
    | .fl, none => none

theorem inc_pop : ∀ (j : ℕ) (a b r t e : List Bool),
    Runs ubCSpec (.run .inc ![a, b, List.replicate j true ++ r, t, e])
      (.run .inc ![a, b, r, List.replicate j false ++ t, e]) j
  | 0, a, b, r, t, e => by simpa using Runs.refl ubCSpec _
  | j + 1, a, b, r, t, e => by
    have h1 : Runs ubCSpec (.run .inc ![a, b, List.replicate (j + 1) true ++ r, t, e])
        (.run .inc ![a, b, List.replicate j true ++ r, false :: t, e]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a b r (false :: t) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem rest_push : ∀ (j : ℕ) (a b c e : List Bool),
    Runs ubCSpec (.run .rest ![a, b, c, List.replicate j false, e])
      (.run .rdA ![a, b, List.replicate j false ++ c, [], e]) (j + 1)
  | 0, a, b, c, e => by
    sm_step
  | j + 1, a, b, c, e => by
    have h1 : Runs ubCSpec (.run .rest ![a, b, c, List.replicate (j + 1) false, e])
        (.run .rest ![a, b, false :: c, List.replicate j false, e]) 1 := by
      sm_step
    have := h1.trans (rest_push j a b (false :: c) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_runs (a b e : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs ubCSpec (.run .inc ![a, b, Nat.bits m, [], e])
      (.run .rdA ![a, b, Nat.bits (m + 1), [], e]) t := by
  obtain ⟨j, r, hc, hr⟩ := StackMachines.split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := StackMachines.bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [StackMachines.bits_succ, hc, StackMachines.incL_ones]
  have h1 := inc_pop j a b r [] e
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs ubCSpec (.run .inc ![a, b, [], List.replicate j false, e])
        (.run .rest ![a, b, [true], List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b [true] e)⟩
  · have h2 : Runs ubCSpec (.run .inc ![a, b, false :: r', List.replicate j false, e])
        (.run .rest ![a, b, true :: r', List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b (true :: r') e)⟩

theorem bits_ne (n : ℕ) (h : n ≠ 0) : Nat.bits n = decide (n % 2 = 1) :: Nat.bits (n / 2) := by
  have e : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
    rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
  have := Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (fun h0 => by
    have : n = 1 := by omega
    subst this; rfl)
  rw [e] at this; exact this

/-- Reader C's big-endian digits are `Nat.bits` reversed. -/
theorem binDigits_eq : ∀ n : ℕ, ReaderC.binDigits n = (Nat.bits n).reverse
  | n => by
    rw [ReaderC.binDigits]
    split_ifs with h
    · subst h; simp
    · rw [bits_ne n h, List.reverse_cons, binDigits_eq (n / 2)]
termination_by n => n
decreasing_by omega

theorem em_loop : ∀ (a c t acc : List Bool),
    Runs ubCSpec (.run .em ![a, acc, c, t, []])
      (.run .em2 ![a, false :: (List.replicate c.length true ++ acc), [], c.reverse ++ t, []])
      (c.length + 1)
  | a, [], t, acc => by
    sm_step
  | a, b :: c, t, acc => by
    have h1 : Runs ubCSpec (.run .em ![a, acc, b :: c, t, []])
        (.run .em ![a, true :: acc, c, b :: t, []]) 1 := by
      sm_step
    have := h1.trans (em_loop a c (b :: t) (true :: acc))
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem em2_loop : ∀ (a L acc : List Bool),
    Runs ubCSpec (.run .em2 ![a, acc, [], L, []]) (.run .rdA ![a, L.reverse ++ acc, [], [], []]) (L.length + 1)
  | a, [], acc => by
    sm_step
  | a, b :: L, acc => by
    have h1 : Runs ubCSpec (.run .em2 ![a, acc, [], b :: L, []]) (.run .em2 ![a, b :: acc, [], L, []]) 1 := by
      sm_step
    have := h1.trans (em2_loop a L (b :: acc))
    simpa [Nat.add_comm, List.append_assoc] using this

theorem encNum_rev (m : ℕ) :
    (ReaderC.encNum m).reverse = Nat.bits m ++ false :: List.replicate (Nat.bits m).length true := by
  simp [ReaderC.encNum, binDigits_eq]

theorem encNum_length_le (m : ℕ) : (ReaderC.encNum m).length ≤ 2 * m + 2 := by
  have := StackMachines.bits_length_le m
  simp only [ReaderC.encNum, binDigits_eq, List.length_append, List.length_replicate, List.length_cons,
    List.length_reverse]
  omega

theorem em_runs (a acc : List Bool) (m : ℕ) :
    Runs ubCSpec (.run .em ![a, acc, Nat.bits m, [], []])
      (.run .rdA ![a, (ReaderC.encNum m).reverse ++ acc, Nat.bits 0, [], []])
      ((Nat.bits m).length + 1 + ((Nat.bits m).length + 1)) := by
  have h1 := em_loop a (Nat.bits m) [] acc
  have h2 := em2_loop a ((Nat.bits m).reverse ++ []) (false :: (List.replicate (Nat.bits m).length true ++ acc))
  have := h1.trans h2
  rw [encNum_rev]
  simpa [List.append_assoc] using this

theorem ubC_length_le : ∀ (m : ℕ) (w : List Bool), (ubC m w).length ≤ 2 * m + 2 * w.length + 2
  | m, true :: true :: w => by
    have := ubC_length_le (m + 1) w
    simp only [ubC, List.length_cons] at this ⊢; omega
  | m, true :: false :: w => by
    have := ubC_length_le 0 w
    have := encNum_length_le m
    simp only [ubC, List.length_cons, List.length_append] at this ⊢; omega
  | m, false :: b :: w => by
    have := ubC_length_le m w
    simp only [ubC, List.length_cons] at this ⊢; omega
  | m, [] => by simp [ubC]
  | m, [x] => by cases x <;> simp [ubC]

/-- Time bound of the reading phase. -/
def bRead (n m : ℕ) : ℕ := n * (4 * (m + n) + 10) + 2

theorem ubC_read : ∀ (w : List Bool) (m : ℕ) (acc : List Bool), ∃ t ≤ bRead w.length m, ∃ m' ≤ m + w.length,
    Runs ubCSpec (.run .rdA ![w, acc, Nat.bits m, [], []])
      (.run .dr ![[], (ubC m w).reverse ++ acc, Nat.bits m', [], []]) t
  | [], m, acc => by
    refine ⟨1, by simp [bRead], m, by simp, Runs.single ?_⟩
    simp [step, popS, ubC]
    try (funext k; fin_cases k <;> simp)
  | [x], m, acc => by
    have h1 : Runs ubCSpec (.run .rdA ![[x], acc, Nat.bits m, [], []])
        (.run (.rdB x) ![[], acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubCSpec (.run (.rdB x) ![[], acc, Nat.bits m, [], []])
        (.run .dr ![[], acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have e : ubC m [x] = [] := by cases x <;> simp [ubC]
    exact ⟨2, by simp [bRead], m, by simp, by simpa [e] using h1.trans h2⟩
  | false :: b :: w, m, acc => by
    have h1 : Runs ubCSpec (.run .rdA ![false :: b :: w, acc, Nat.bits m, [], []])
        (.run (.rdB false) ![b :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubCSpec (.run (.rdB false) ![b :: w, acc, Nat.bits m, [], []])
        (.run .rdA ![w, b :: acc, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t, ht, m', hm', h3⟩ := ubC_read w m (b :: acc)
    refine ⟨1 + 1 + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := (h1.trans h2).trans h3
      simpa [ubC] using this
  | true :: true :: w, m, acc => by
    have h1 : Runs ubCSpec (.run .rdA ![true :: true :: w, acc, Nat.bits m, [], []])
        (.run (.rdB true) ![true :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubCSpec (.run (.rdB true) ![true :: w, acc, Nat.bits m, [], []])
        (.run .inc ![w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t₁, ht₁, h3⟩ := inc_runs w acc [] m
    obtain ⟨t, ht, m', hm', h4⟩ := ubC_read w (m + 1) acc
    refine ⟨1 + 1 + t₁ + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := ((h1.trans h2).trans h3).trans h4
      simpa [ubC] using this
  | true :: false :: w, m, acc => by
    have h1 : Runs ubCSpec (.run .rdA ![true :: false :: w, acc, Nat.bits m, [], []])
        (.run (.rdB true) ![false :: w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs ubCSpec (.run (.rdB true) ![false :: w, acc, Nat.bits m, [], []])
        (.run .em ![w, acc, Nat.bits m, [], []]) 1 := by
      sm_step
    have h3 := em_runs w acc m
    obtain ⟨t, ht, m', hm', h4⟩ := ubC_read w 0 ((ReaderC.encNum m).reverse ++ acc)
    have hb := StackMachines.bits_length_le m
    refine ⟨1 + 1 + ((Nat.bits m).length + 1 + ((Nat.bits m).length + 1)) + t, ?_, m', by simp; omega, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := ((h1.trans h2).trans h3).trans h4
      simpa [ubC, List.reverse_append, List.append_assoc] using this

theorem dr_loop : ∀ (c acc : List Bool),
    Runs ubCSpec (.run .dr ![[], acc, c, [], []]) (.run .fl ![[], acc, [], [], []]) (c.length + 1)
  | [], acc => by
    sm_step
  | b :: c, acc => by
    have h1 : Runs ubCSpec (.run .dr ![[], acc, b :: c, [], []]) (.run .dr ![[], acc, c, [], []]) 1 := by
      sm_step
    have := h1.trans (dr_loop c acc)
    simpa [Nat.add_comm] using this

theorem fl_loop : ∀ (z out : List Bool),
    Runs ubCSpec (.run .fl ![[], z, [], [], out]) (.done ![[], [], [], [], z.reverse ++ out]) (z.length + 1)
  | [], out => by
    sm_step
  | b :: z, out => by
    have h1 : Runs ubCSpec (.run .fl ![[], b :: z, [], [], out]) (.run .fl ![[], z, [], [], b :: out]) 1 := by
      sm_step
    have := h1.trans (fl_loop z (b :: out))
    simpa [Nat.add_comm] using this

/-- **The pair-stream decoder `ub 0` is a polynomial-time TM2 computation.** -/
noncomputable def ubCComp : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (ubC 0) :=
  computable ubCSpec .rdA 0 4 (ubC 0) (4 * Polynomial.X ^ 2 + 13 * Polynomial.X + 6) fun w => by
    obtain ⟨t, ht, m', hm', h1⟩ := ubC_read w 0 []
    have h2 := dr_loop (Nat.bits m') ((ubC 0 w).reverse ++ [])
    have h3 := fl_loop ((ubC 0 w).reverse ++ []) []
    refine ⟨t + ((Nat.bits m').length + 1) + (((ubC 0 w).reverse ++ []).length + 1), ?_, ?_⟩
    · have := ubC_length_le 0 w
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

theorem ubCComp_fin : ∀ k, Finite (ubCComp.tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)

end UGC

#print axioms UGC.ubCComp
#print axioms UGC.ubCComp_fin
