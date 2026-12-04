import Closure.StackMachine

/-!
# Three general polynomial-time stack machines (general tools for target O)

Written as `StackMachine.Spec`s and compiled by `StackMachine.computable`:

* `reverse`: `TM2ComputableInPolyTime id id List.reverse` (time `|w| + 1`);
* `transducer δ fin c`: a finite-state transducer that writes a **list** of bits per input bit
  (at most `c`) and a final list at the end of the input (generalizes run 0028Z's one-bit
  `TM2Transducer`), time `(c+1)|w| + c + 2`;
* `countHeader`: input read in pairs, `[true, _]` = one tick, `[false, b]` = payload bit `b`;
  output `frameL (Nat.bits ticks) ++ payload`: a **binary counter** prepended as a header
  (`frameL` = `true, b` per bit, `false` at the end, LSB first; it is OAI's `frame`), time
  quadratic.

With `TM2Compose.Poly'.compPoly` these compose: e.g. `reverse ∘ transducer ∘ reverse` is a
right-to-left transducer, and `countHeader ∘ …` puts a count of anything a transducer can mark
in front of a word.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace StackMachines

/-- One machine step, proved by evaluating the pure step function. -/
macro "sm_step" : tactic => `(tactic| (
  apply Runs.single
  simp [step, popS, List.replicate_succ]
  try (funext k; fin_cases k <;> simp)))

theorem upd2 (w : List Bool) : Function.update (fun _ => ([] : List Bool)) (0 : Fin 2) w = ![w, []] := by
  funext k; fin_cases k <;> rfl
theorem upd2' (w : List Bool) : Function.update (fun _ => ([] : List Bool)) (1 : Fin 2) w = ![[], w] := by
  funext k; fin_cases k <;> rfl
theorem upd3 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 3) w = ![w, [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd3' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (2 : Fin 3) w = ![[], [], w] := by
  funext k; fin_cases k <;> rfl
theorem upd5 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 5) w = ![w, [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd5' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (4 : Fin 5) w = ![[], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-! ## Reverse -/

@[simp] def revSpec : Spec (Fin 2) Unit where
  rd _ := some 0
  δ _ o := match o with
    | some b => some ((), ![[], [b]])
    | none => none

theorem rev_loop : ∀ (w acc : List Bool),
    Runs revSpec (.run () ![w, acc]) (.run () ![[], w.reverse ++ acc]) w.length
  | [], acc => by simpa using Runs.refl revSpec (.run () ![[], acc])
  | b :: w, acc => by
    have h1 : Runs revSpec (.run () ![b :: w, acc]) (.run () ![w, b :: acc]) 1 := by
      sm_step
    have := h1.trans (rev_loop w (b :: acc))
    simpa [Nat.add_comm] using this

theorem rev_runs (w : List Bool) :
    Runs revSpec (.run () ![w, []]) (.done ![[], w.reverse]) (w.length + 1) := by
  refine (rev_loop w []).trans (Runs.single ?_)
  simp [step, popS]

/-- **Reversal is a polynomial-time TM2 computation.** -/
noncomputable def reverse : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) List.reverse :=
  computable revSpec () 0 1 List.reverse (Polynomial.X + 1) fun w =>
    ⟨w.length + 1, by simp, by rw [upd2, upd2']; exact rev_runs w⟩

/-! ## Finite-state transducers with list outputs and a final output -/

section Transducer

variable {Qt : Type} (δt : Qt → Bool → Qt × List Bool) (fin : Qt → List Bool)

/-- The transduction: `δt` per input bit, `fin` at the end. -/
@[simp] def runT : Qt → List Bool → List Bool
  | q, [] => fin q
  | q, b :: bs => (δt q b).2 ++ runT (δt q b).1 bs

theorem runT_length_le (c : ℕ) (hc : ∀ q b, (δt q b).2.length ≤ c) (hf : ∀ q, (fin q).length ≤ c) :
    ∀ (q : Qt) (w : List Bool), (runT δt fin q w).length ≤ c * w.length + c
  | q, [] => by simpa [runT] using hf q
  | q, b :: bs => by
    have := runT_length_le c hc hf (δt q b).1 bs
    have := hc q b
    simp only [runT, List.length_append, List.length_cons]
    nlinarith

/-- States: `some q` = reading in state `q`; `none` = flushing the buffer. -/
@[simp] def gtSpec : Spec (Fin 3) (Option Qt) where
  rd q := match q with
    | some _ => some 0
    | none => some 1
  δ q o := match q, o with
    | some q, some b => some (some (δt q b).1, ![[], (δt q b).2.reverse, []])
    | some q, none => some (none, ![[], (fin q).reverse, []])
    | none, some b => some (none, ![[], [], [b]])
    | none, none => none

theorem gt_read : ∀ (w : List Bool) (q : Qt) (buf : List Bool),
    Runs (gtSpec δt fin) (.run (some q) ![w, buf, []])
      (.run none ![[], (runT δt fin q w).reverse ++ buf, []]) (w.length + 1)
  | [], q, buf => by
    sm_step
  | b :: w, q, buf => by
    have h1 : Runs (gtSpec δt fin) (.run (some q) ![b :: w, buf, []])
        (.run (some (δt q b).1) ![w, (δt q b).2.reverse ++ buf, []]) 1 := by
      sm_step
    have := h1.trans (gt_read w (δt q b).1 ((δt q b).2.reverse ++ buf))
    simpa [runT, Nat.add_comm, List.reverse_append] using this

theorem gt_flush : ∀ (z out : List Bool),
    Runs (gtSpec δt fin) (.run none ![[], z, out]) (.done ![[], [], z.reverse ++ out]) (z.length + 1)
  | [], out => by
    sm_step
  | b :: z, out => by
    have h1 : Runs (gtSpec δt fin) (.run none ![[], b :: z, out]) (.run none ![[], z, b :: out]) 1 := by
      sm_step
    have := h1.trans (gt_flush z (b :: out))
    simpa [Nat.add_comm] using this

variable [Fintype Qt]

/-- **A finite-state transducer with bounded list outputs is a polynomial-time TM2
computation.** -/
noncomputable def transducer (q₀ : Qt) (c : ℕ) (hc : ∀ q b, (δt q b).2.length ≤ c)
    (hf : ∀ q, (fin q).length ≤ c) :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (runT δt fin q₀) :=
  computable (gtSpec δt fin) (some q₀) 0 2 (runT δt fin q₀)
    (Polynomial.C (c + 1) * Polynomial.X + Polynomial.C (c + 2)) fun w => by
    refine ⟨w.length + 1 + ((runT δt fin q₀ w).length + 1), ?_, ?_⟩
    · have := runT_length_le δt fin c hc hf q₀ w
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      push_cast
      nlinarith
    · rw [upd3, upd3']
      have h1 := gt_read δt fin w q₀ []
      rw [List.append_nil] at h1
      have := h1.trans (gt_flush δt fin (runT δt fin q₀ w).reverse [])
      simpa using this

end Transducer

/-! ## Counter header -/

/-- OAI's `frame`, restated here. -/
def frameL : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frameL bs

@[simp] def ticks : List Bool → ℕ
  | true :: _ :: w => ticks w + 1
  | false :: _ :: w => ticks w
  | _ => 0

@[simp] def payload : List Bool → List Bool
  | true :: _ :: w => payload w
  | false :: b :: w => b :: payload w
  | _ => []

/-- The function computed by `countHeader`. -/
def chFun (w : List Bool) : List Bool := frameL (Nat.bits (ticks w)) ++ payload w

theorem ticks_le : ∀ w : List Bool, ticks w ≤ w.length
  | true :: _ :: w => by have := ticks_le w; simp [ticks]; omega
  | false :: _ :: w => by have := ticks_le w; simp [ticks]; omega
  | [] => by simp [ticks]
  | [_] => by simp [ticks]

theorem payload_le : ∀ w : List Bool, (payload w).length ≤ w.length
  | true :: _ :: w => by have := payload_le w; simp [payload]; omega
  | false :: _ :: w => by have := payload_le w; simp [payload]; omega
  | [] => by simp [payload]
  | [_] => by simp [payload]

/-- Binary increment, LSB first. -/
def incL : List Bool → List Bool
  | [] => [true]
  | false :: r => true :: r
  | true :: r => false :: incL r

theorem bits_succ : ∀ m : ℕ, Nat.bits (m + 1) = incL (Nat.bits m)
  | m => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · by_cases hk : k = 0
      · subst hk; simp [incL, Nat.bits]
      · rw [Nat.bit1_bits, Nat.bit0_bits k hk]; rfl
    · have ih := bits_succ k
      rw [Nat.bit1_bits, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.bit0_bits _ (by omega), ih]
      rfl

theorem bits_length_le : ∀ m : ℕ, (Nat.bits m).length ≤ m
  | m => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · by_cases hk : k = 0
      · subst hk; simp
      · rw [Nat.bit0_bits k hk]
        have := bits_length_le k
        simp; omega
    · rw [Nat.bit1_bits]
      have := bits_length_le k
      simp; omega

inductive CHQ | rdA | rdB (t : Bool) | inc | rest | fl | xC | em
  deriving DecidableEq, Fintype

@[simp] def nil5 : Fin 5 → List Bool := ![[], [], [], [], []]

@[simp] def chSpec : Spec (Fin 5) CHQ where
  rd q := match q with
    | .rdA => some 0
    | .rdB _ => some 0
    | .inc => some 2
    | .rest => some 3
    | .fl => some 1
    | .xC => some 2
    | .em => some 3
  δ q o := match q, o with
    | .rdA, none => some (.fl, nil5)
    | .rdA, some t => some (.rdB t, nil5)
    | .rdB _, none => some (.fl, nil5)
    | .rdB true, some _ => some (.inc, nil5)
    | .rdB false, some b => some (.rdA, ![[], [b], [], [], []])
    | .inc, some true => some (.inc, ![[], [], [], [false], []])
    | .inc, _ => some (.rest, ![[], [], [true], [], []])
    | .rest, some b => some (.rest, ![[], [], [b], [], []])
    | .rest, none => some (.rdA, nil5)
    | .fl, some b => some (.fl, ![[], [], [], [], [b]])
    | .fl, none => some (.xC, ![[], [], [], [], [false]])
    | .xC, some b => some (.xC, ![[], [], [], [b], []])
    | .xC, none => some (.em, nil5)
    | .em, some b => some (.em, ![[], [], [], [], [true, b]])
    | .em, none => none

theorem inc_pop : ∀ (j : ℕ) (a b r t e : List Bool),
    Runs chSpec (.run .inc ![a, b, List.replicate j true ++ r, t, e])
      (.run .inc ![a, b, r, List.replicate j false ++ t, e]) j
  | 0, a, b, r, t, e => by simpa using Runs.refl chSpec _
  | j + 1, a, b, r, t, e => by
    have h1 : Runs chSpec (.run .inc ![a, b, List.replicate (j + 1) true ++ r, t, e])
        (.run .inc ![a, b, List.replicate j true ++ r, false :: t, e]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a b r (false :: t) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem rest_push : ∀ (j : ℕ) (a b c e : List Bool),
    Runs chSpec (.run .rest ![a, b, c, List.replicate j false, e])
      (.run .rdA ![a, b, List.replicate j false ++ c, [], e]) (j + 1)
  | 0, a, b, c, e => by
    sm_step
  | j + 1, a, b, c, e => by
    have h1 : Runs chSpec (.run .rest ![a, b, c, List.replicate (j + 1) false, e])
        (.run .rest ![a, b, false :: c, List.replicate j false, e]) 1 := by
      sm_step
    have := h1.trans (rest_push j a b (false :: c) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem split_ones : ∀ c : List Bool, ∃ j r, c = List.replicate j true ++ r ∧
    (r = [] ∨ ∃ r', r = false :: r')
  | [] => ⟨0, [], by simp⟩
  | false :: c => ⟨0, false :: c, by simp⟩
  | true :: c => by
    obtain ⟨j, r, h, hr⟩ := split_ones c
    exact ⟨j + 1, r, by simp [h, List.replicate_succ], hr⟩

theorem incL_ones (j : ℕ) (r : List Bool) :
    incL (List.replicate j true ++ r) = List.replicate j false ++ incL r := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, incL, ih]

theorem inc_runs (a b e : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs chSpec (.run .inc ![a, b, Nat.bits m, [], e])
      (.run .rdA ![a, b, Nat.bits (m + 1), [], e]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := inc_pop j a b r [] e
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs chSpec (.run .inc ![a, b, [], List.replicate j false, e])
        (.run .rest ![a, b, [true], List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b [true] e)⟩
  · have h2 : Runs chSpec (.run .inc ![a, b, false :: r', List.replicate j false, e])
        (.run .rest ![a, b, true :: r', List.replicate j false, e]) 1 := by
      sm_step
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push j a b (true :: r') e)⟩

/-- Time bound of the reading phase. -/
def bRead (n m : ℕ) : ℕ := n * (2 * (m + n) + 6) + 2

theorem ch_read : ∀ (w : List Bool) (m : ℕ) (buf : List Bool), ∃ t ≤ bRead w.length m,
    Runs chSpec (.run .rdA ![w, buf, Nat.bits m, [], []])
      (.run .fl ![[], (payload w).reverse ++ buf, Nat.bits (m + ticks w), [], []]) t
  | [], m, buf => by
    refine ⟨1, by simp [bRead], Runs.single ?_⟩
    simp [step, popS]
    try (funext k; fin_cases k <;> simp)
  | [x], m, buf => by
    have h1 : Runs chSpec (.run .rdA ![[x], buf, Nat.bits m, [], []])
        (.run (.rdB x) ![[], buf, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs chSpec (.run (.rdB x) ![[], buf, Nat.bits m, [], []])
        (.run .fl ![[], (payload [x]).reverse ++ buf, Nat.bits (m + ticks [x]), [], []]) 1 := by
      sm_step
    exact ⟨2, by simp [bRead], h1.trans h2⟩
  | false :: b :: w, m, buf => by
    have h1 : Runs chSpec (.run .rdA ![false :: b :: w, buf, Nat.bits m, [], []])
        (.run (.rdB false) ![b :: w, buf, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs chSpec (.run (.rdB false) ![b :: w, buf, Nat.bits m, [], []])
        (.run .rdA ![w, b :: buf, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t, ht, h3⟩ := ch_read w m (b :: buf)
    refine ⟨1 + 1 + t, ?_, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := (h1.trans h2).trans h3
      simpa [payload, ticks] using this
  | true :: b :: w, m, buf => by
    have h1 : Runs chSpec (.run .rdA ![true :: b :: w, buf, Nat.bits m, [], []])
        (.run (.rdB true) ![b :: w, buf, Nat.bits m, [], []]) 1 := by
      sm_step
    have h2 : Runs chSpec (.run (.rdB true) ![b :: w, buf, Nat.bits m, [], []])
        (.run .inc ![w, buf, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t₁, ht₁, h3⟩ := inc_runs w buf [] m
    obtain ⟨t, ht, h4⟩ := ch_read w (m + 1) buf
    refine ⟨1 + 1 + t₁ + t, ?_, ?_⟩
    · simp only [bRead, List.length_cons] at ht ⊢; nlinarith
    · have := ((h1.trans h2).trans h3).trans h4
      simpa [payload, ticks, Nat.add_assoc, Nat.add_comm 1] using this

theorem fl_loop : ∀ (z c out : List Bool),
    Runs chSpec (.run .fl ![[], z, c, [], out]) (.run .xC ![[], [], c, [], false :: (z.reverse ++ out)])
      (z.length + 1)
  | [], c, out => by
    sm_step
  | b :: z, c, out => by
    have h1 : Runs chSpec (.run .fl ![[], b :: z, c, [], out]) (.run .fl ![[], z, c, [], b :: out]) 1 := by
      sm_step
    have := h1.trans (fl_loop z c (b :: out))
    simpa [Nat.add_comm] using this

theorem xc_loop : ∀ (c t out : List Bool),
    Runs chSpec (.run .xC ![[], [], c, t, out]) (.run .em ![[], [], [], c.reverse ++ t, out])
      (c.length + 1)
  | [], t, out => by
    sm_step
  | b :: c, t, out => by
    have h1 : Runs chSpec (.run .xC ![[], [], b :: c, t, out]) (.run .xC ![[], [], c, b :: t, out]) 1 := by
      sm_step
    have := h1.trans (xc_loop c (b :: t) out)
    simpa [Nat.add_comm] using this

@[simp] def emitL : List Bool → List Bool → List Bool
  | [], o => o
  | b :: x, o => emitL x (true :: b :: o)

theorem em_loop : ∀ (x out : List Bool),
    Runs chSpec (.run .em ![[], [], [], x, out]) (.done ![[], [], [], [], emitL x out]) (x.length + 1)
  | [], out => by
    sm_step
  | b :: x, out => by
    have h1 : Runs chSpec (.run .em ![[], [], [], b :: x, out])
        (.run .em ![[], [], [], x, true :: b :: out]) 1 := by
      sm_step
    have := h1.trans (em_loop x (true :: b :: out))
    simpa [Nat.add_comm, emitL] using this

theorem emitL_append : ∀ (x y o : List Bool), emitL (x ++ y) o = emitL y (emitL x o)
  | [], y, o => rfl
  | b :: x, y, o => emitL_append x y _

theorem emitL_frame : ∀ (c p : List Bool), emitL c.reverse (false :: p) = frameL c ++ p
  | [], p => rfl
  | b :: c, p => by
    rw [List.reverse_cons, emitL_append, emitL_frame c p]
    rfl

/-- **Prepending a binary count (`frameL` of `Nat.bits`) is a polynomial-time TM2
computation.** -/
noncomputable def countHeader : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) chFun :=
  computable chSpec .rdA 0 4 chFun
    (2 * Polynomial.X ^ 2 + 9 * Polynomial.X + 5) fun w => by
    obtain ⟨t, ht, h1⟩ := ch_read w 0 []
    simp only [List.append_nil, Nat.zero_add] at h1
    have h2 := fl_loop (payload w).reverse (Nat.bits (ticks w)) []
    have h3 := xc_loop (Nat.bits (ticks w)) [] (false :: ((payload w).reverse.reverse ++ []))
    have h4 := em_loop ((Nat.bits (ticks w)).reverse ++ [])
      (false :: ((payload w).reverse.reverse ++ []))
    refine ⟨t + ((payload w).reverse.length + 1) + ((Nat.bits (ticks w)).length + 1) +
      (((Nat.bits (ticks w)).reverse ++ []).length + 1), ?_, ?_⟩
    · have := payload_le w
      have := ticks_le w
      have := bits_length_le (ticks w)
      simp only [bRead, Nat.zero_add] at ht
      simp only [List.length_reverse, List.append_nil, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      nlinarith
    · rw [upd5, upd5']
      have := ((h1.trans h2).trans h3).trans h4
      simp only [List.append_nil, List.reverse_reverse, Nat.zero_add] at this
      rw [emitL_frame, Nat.zero_bits] at this
      simpa only [chFun, List.append_nil] using this

end StackMachines

#print axioms StackMachines.reverse
#print axioms StackMachines.transducer
#print axioms StackMachines.countHeader
