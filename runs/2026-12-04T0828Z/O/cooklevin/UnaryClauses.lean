import Closure.StackMachines

/-!
# From OpenAI's unary 3SAT code to framed-binary literal streams (general tool, Cook–Levin link)

OpenAI's Cook–Levin theorem (`BinPackingGames.Foundations.Complexity.CookLevin.Completeness.threeSATReduction`,
family BinPacking) reduces every NP language to 3SAT written in a **unary** code: `formulaBits φ` is the list
of words `1^n 0` for `variables`, `clauses.length`, then six per clause (index, sign as 0/1, three times).
The frozen 3SAT statements of other families use **framed binary** names (`frame (Nat.bits n)`, sign first):
the Unique Games family (`BinaryLanguage.language`) and the independent-sets family (`formulaBits` with a
count header). This file gives one polynomial-time stack machine, with three parameters, that rewrites the
unary code into either binary code:

* `Par.cnt`: write the clause count (second unary word) as a framed binary header;
* `Par.flag`: bits written before each clause (`[true]` for Unique Games, `frame [true, true]` = the
  framed length 3 for independent sets);
* `Par.endm`: bits written at the end (`[false]` for Unique Games, none for independent sets).

`fn P` is the function, given by a pure per-bit description `stepA` (a finite control with a natural number
counter); `computable P : TM2ComputableInPolyTime id id (fn P)` (time `4n² + (|flag|+6)n + |endm| + 3`);
`fn_formula` evaluates `fn P` on every unary formula code. Machine: five stacks (input, binary counter LSB
first, carry, output buffer reversed, output); the counter is incremented per unary tick (as in run 0228Z's
`countHeader`) and emptied into the buffer as `frame` at the end of each name.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UnaryClauses

/-! ## The function, by a per-bit description -/

/-- Parameters of the output code. -/
structure Par where
  cnt : Bool
  flag : List Bool
  endm : List Bool

/-- Control states of the per-bit description. -/
inductive Ab
  | skipV | skipC | cnt | cstart | idx (l : Fin 3) | pos (l : Fin 3) | posT (l : Fin 3)
  deriving DecidableEq

/-- After literal `l` of a clause. -/
def nxt (l : Fin 3) : Ab := if l = 2 then .cstart else .idx (l + 1)

/-- One input bit: next state, next counter, bits appended to the output. -/
def stepA (P : Par) : Ab → ℕ → Bool → Ab × ℕ × List Bool
  | .skipV, m, true => (.skipV, m, [])
  | .skipV, m, false => (if P.cnt then .cnt else .skipC, m, [])
  | .skipC, m, true => (.skipC, m, [])
  | .skipC, m, false => (.cstart, m, [])
  | .cnt, m, true => (.cnt, m + 1, [])
  | .cnt, m, false => (.cstart, 0, frameL (Nat.bits m))
  | .cstart, m, true => (.idx 0, m + 1, P.flag)
  | .cstart, m, false => (.pos 0, m, P.flag)
  | .idx l, m, true => (.idx l, m + 1, [])
  | .idx l, m, false => (.pos l, m, [])
  | .pos l, m, true => (.posT l, m, [])
  | .pos l, m, false => (nxt l, 0, false :: frameL (Nat.bits m))
  | .posT l, m, true => (.posT l, m, [])
  | .posT l, m, false => (nxt l, 0, true :: frameL (Nat.bits m))

/-- Bits appended at the end of the input. -/
def finA (P : Par) : Ab → List Bool
  | .cstart => P.endm
  | _ => []

/-- Output and final counter. -/
def runA (P : Par) : Ab → ℕ → List Bool → List Bool × ℕ
  | A, m, [] => (finA P A, m)
  | A, m, b :: w =>
    ((stepA P A m b).2.2 ++ (runA P (stepA P A m b).1 (stepA P A m b).2.1 w).1,
     (runA P (stepA P A m b).1 (stepA P A m b).2.1 w).2)

/-- **The function computed by the machine.** -/
def fn (P : Par) (w : List Bool) : List Bool := (runA P .skipV 0 w).1

/-! ## The stack machine -/

/-- Machine states: the reading states of `Ab`, the counter increment (`inc`, `rest`) and the counter
output (`em`) with their return context (`none` = the count header, `some l` = literal `l`), clearing the
counter (`clr`), flushing the buffer (`fl`). -/
inductive Q
  | skipV | skipC | cnt | cstart | idx (l : Fin 3) | pos (l : Fin 3) | posT (l : Fin 3)
  | inc (c : Option (Fin 3)) | rest (c : Option (Fin 3)) | em (c : Option (Fin 3)) | clr | fl
  deriving DecidableEq, Fintype

@[simp] def qOf : Ab → Q
  | .skipV => .skipV
  | .skipC => .skipC
  | .cnt => .cnt
  | .cstart => .cstart
  | .idx l => .idx l
  | .pos l => .pos l
  | .posT l => .posT l

@[simp] def rdret : Option (Fin 3) → Q
  | none => .cnt
  | some l => .idx l

@[simp] def emret : Option (Fin 3) → Q
  | none => .cstart
  | some l => qOf (nxt l)

/-- Stacks: 0 input, 1 counter, 2 carry, 3 buffer (reversed output), 4 output. -/
@[simp] def spec (P : Par) : Spec (Fin 5) Q where
  rd q := match q with
    | .skipV => some 0
    | .skipC => some 0
    | .cnt => some 0
    | .cstart => some 0
    | .idx _ => some 0
    | .pos _ => some 0
    | .posT _ => some 0
    | .inc _ => some 1
    | .rest _ => some 2
    | .em _ => some 1
    | .clr => some 1
    | .fl => some 3
  δ q o := match q, o with
    | .skipV, some true => some (.skipV, nil5)
    | .skipV, some false => some (qOf (if P.cnt then .cnt else .skipC), nil5)
    | .skipV, none => some (.clr, nil5)
    | .skipC, some true => some (.skipC, nil5)
    | .skipC, some false => some (.cstart, nil5)
    | .skipC, none => some (.clr, nil5)
    | .cnt, some true => some (.inc none, nil5)
    | .cnt, some false => some (.em none, nil5)
    | .cnt, none => some (.clr, nil5)
    | .cstart, some true => some (.inc (some 0), ![[], [], [], P.flag.reverse, []])
    | .cstart, some false => some (.pos 0, ![[], [], [], P.flag.reverse, []])
    | .cstart, none => some (.clr, ![[], [], [], P.endm.reverse, []])
    | .idx l, some true => some (.inc (some l), nil5)
    | .idx l, some false => some (.pos l, nil5)
    | .idx _, none => some (.clr, nil5)
    | .pos l, some true => some (.posT l, nil5)
    | .pos l, some false => some (.em (some l), ![[], [], [], [false], []])
    | .pos _, none => some (.clr, nil5)
    | .posT l, some true => some (.posT l, nil5)
    | .posT l, some false => some (.em (some l), ![[], [], [], [true], []])
    | .posT _, none => some (.clr, nil5)
    | .inc c, some true => some (.inc c, ![[], [], [false], [], []])
    | .inc c, some false => some (.rest c, ![[], [true], [], [], []])
    | .inc c, none => some (.rest c, ![[], [true], [], [], []])
    | .rest c, some b => some (.rest c, ![[], [b], [], [], []])
    | .rest c, none => some (rdret c, nil5)
    | .em c, some b => some (.em c, ![[], [], [], [b, true], []])
    | .em c, none => some (emret c, ![[], [], [], [false], []])
    | .clr, some _ => some (.clr, nil5)
    | .clr, none => some (.fl, nil5)
    | .fl, some b => some (.fl, ![[], [], [], [], [b]])
    | .fl, none => none

variable (P : Par)

/-- One machine step, proved by evaluating the pure step function (run 0228Z's `sm2`, with this
file's definitions unfolded). -/
macro "sm2" : tactic => `(tactic| (
  apply Runs.single
  simp [step, popS, List.replicate_succ, stepA, frameL, nxt, finA]
  try (funext k; fin_cases k <;> simp)))

/-! ### Counter increment -/

theorem inc_pop (c : Option (Fin 3)) : ∀ (j : ℕ) (a r t buf e : List Bool),
    Runs (spec P) (.run (.inc c) ![a, List.replicate j true ++ r, t, buf, e])
      (.run (.inc c) ![a, r, List.replicate j false ++ t, buf, e]) j
  | 0, a, r, t, buf, e => by simpa using Runs.refl (spec P) _
  | j + 1, a, r, t, buf, e => by
    have h1 : Runs (spec P) (.run (.inc c) ![a, List.replicate (j + 1) true ++ r, t, buf, e])
        (.run (.inc c) ![a, List.replicate j true ++ r, false :: t, buf, e]) 1 := by
      sm2
    have := h1.trans (inc_pop c j a r (false :: t) buf e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem rest_push (c : Option (Fin 3)) : ∀ (j : ℕ) (a x buf e : List Bool),
    Runs (spec P) (.run (.rest c) ![a, x, List.replicate j false, buf, e])
      (.run (rdret c) ![a, List.replicate j false ++ x, [], buf, e]) (j + 1)
  | 0, a, x, buf, e => by
    sm2
  | j + 1, a, x, buf, e => by
    have h1 : Runs (spec P) (.run (.rest c) ![a, x, List.replicate (j + 1) false, buf, e])
        (.run (.rest c) ![a, false :: x, List.replicate j false, buf, e]) 1 := by
      sm2
    have := h1.trans (rest_push c j a (false :: x) buf e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_runs (c : Option (Fin 3)) (a buf e : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs (spec P) (.run (.inc c) ![a, Nat.bits m, [], buf, e])
      (.run (rdret c) ![a, Nat.bits (m + 1), [], buf, e]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := inc_pop P c j a r [] buf e
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs (spec P) (.run (.inc c) ![a, [], List.replicate j false, buf, e])
        (.run (.rest c) ![a, [true], List.replicate j false, buf, e]) 1 := by
      sm2
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push P c j a [true] buf e)⟩
  · have h2 : Runs (spec P) (.run (.inc c) ![a, false :: r', List.replicate j false, buf, e])
        (.run (.rest c) ![a, true :: r', List.replicate j false, buf, e]) 1 := by
      sm2
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans (rest_push P c j a (true :: r') buf e)⟩

/-! ### Counter output, clearing, flushing -/

theorem em_runs (c : Option (Fin 3)) (a e : List Bool) : ∀ (x buf : List Bool),
    Runs (spec P) (.run (.em c) ![a, x, [], buf, e])
      (.run (emret c) ![a, [], [], (frameL x).reverse ++ buf, e]) (x.length + 1)
  | [], buf => by
    sm2
  | b :: x, buf => by
    have h1 : Runs (spec P) (.run (.em c) ![a, b :: x, [], buf, e])
        (.run (.em c) ![a, x, [], b :: true :: buf, e]) 1 := by
      sm2
    have := h1.trans (em_runs c a e x (b :: true :: buf))
    simpa [frameL, Nat.add_comm, List.append_assoc] using this

theorem clr_runs : ∀ (x buf : List Bool),
    Runs (spec P) (.run .clr ![[], x, [], buf, []]) (.run .fl ![[], [], [], buf, []]) (x.length + 1)
  | [], buf => by
    sm2
  | b :: x, buf => by
    have h1 : Runs (spec P) (.run .clr ![[], b :: x, [], buf, []]) (.run .clr ![[], x, [], buf, []]) 1 := by
      sm2
    have := h1.trans (clr_runs x buf)
    simpa [Nat.add_comm] using this

theorem fl_runs : ∀ (z out : List Bool),
    Runs (spec P) (.run .fl ![[], [], [], z, out]) (.done ![[], [], [], [], z.reverse ++ out])
      (z.length + 1)
  | [], out => by
    sm2
  | b :: z, out => by
    have h1 : Runs (spec P) (.run .fl ![[], [], [], b :: z, out]) (.run .fl ![[], [], [], z, b :: out]) 1 := by
      sm2
    have := h1.trans (fl_runs z (b :: out))
    simpa [Nat.add_comm] using this

/-! ### One input bit, and the reading phase -/

theorem frameL_length : ∀ x : List Bool, (frameL x).length = 2 * x.length + 1
  | [] => rfl
  | b :: x => by simp [frameL, frameL_length x]; ring

theorem stepA_m_le (A : Ab) (m : ℕ) (b : Bool) : (stepA P A m b).2.1 ≤ m + 1 := by
  cases A <;> cases b <;> simp [stepA]

theorem stepA_out_le (A : Ab) (m : ℕ) (b : Bool) :
    (stepA P A m b).2.2.length ≤ P.flag.length + 2 * m + 2 := by
  have := bits_length_le m
  cases A <;> cases b <;> simp [stepA, frameL_length] <;> omega

theorem step_runs (A : Ab) (m : ℕ) (b : Bool) (w buf : List Bool) : ∃ t ≤ 2 * m + 3,
    Runs (spec P) (.run (qOf A) ![b :: w, Nat.bits m, [], buf, []])
      (.run (qOf (stepA P A m b).1) ![w, Nat.bits (stepA P A m b).2.1, [],
        (stepA P A m b).2.2.reverse ++ buf, []]) t := by
  have hb := bits_length_le m
  cases A <;> cases b
  -- skipV
  · exact ⟨1, by omega, by sm2⟩
  · exact ⟨1, by omega, by sm2⟩
  -- skipC
  · exact ⟨1, by omega, by sm2⟩
  · exact ⟨1, by omega, by sm2⟩
  -- cnt, false: emit the header
  · have h1 : Runs (spec P) (.run .cnt ![false :: w, Nat.bits m, [], buf, []])
        (.run (.em none) ![w, Nat.bits m, [], buf, []]) 1 := by sm2
    have := h1.trans (em_runs P none w [] (Nat.bits m) buf)
    exact ⟨1 + ((Nat.bits m).length + 1), by omega, by simpa [stepA] using this⟩
  -- cnt, true: increment
  · have h1 : Runs (spec P) (.run .cnt ![true :: w, Nat.bits m, [], buf, []])
        (.run (.inc none) ![w, Nat.bits m, [], buf, []]) 1 := by sm2
    obtain ⟨t, ht, h2⟩ := inc_runs P none w buf [] m
    exact ⟨1 + t, by omega, by simpa [stepA] using h1.trans h2⟩
  -- cstart, false
  · exact ⟨1, by omega, by sm2⟩
  -- cstart, true
  · have h1 : Runs (spec P) (.run .cstart ![true :: w, Nat.bits m, [], buf, []])
        (.run (.inc (some 0)) ![w, Nat.bits m, [], P.flag.reverse ++ buf, []]) 1 := by sm2
    obtain ⟨t, ht, h2⟩ := inc_runs P (some 0) w (P.flag.reverse ++ buf) [] m
    exact ⟨1 + t, by omega, by simpa [stepA] using h1.trans h2⟩
  -- idx, false
  · exact ⟨1, by omega, by sm2⟩
  -- idx, true
  · rename_i l
    have h1 : Runs (spec P) (.run (.idx l) ![true :: w, Nat.bits m, [], buf, []])
        (.run (.inc (some l)) ![w, Nat.bits m, [], buf, []]) 1 := by sm2
    obtain ⟨t, ht, h2⟩ := inc_runs P (some l) w buf [] m
    exact ⟨1 + t, by omega, by simpa [stepA] using h1.trans h2⟩
  -- pos, false: sign false, emit the name
  · rename_i l
    have h1 : Runs (spec P) (.run (.pos l) ![false :: w, Nat.bits m, [], buf, []])
        (.run (.em (some l)) ![w, Nat.bits m, [], false :: buf, []]) 1 := by sm2
    have := h1.trans (em_runs P (some l) w [] (Nat.bits m) (false :: buf))
    exact ⟨1 + ((Nat.bits m).length + 1), by omega, by simpa [stepA, List.append_assoc] using this⟩
  -- pos, true
  · exact ⟨1, by omega, by sm2⟩
  -- posT, false: sign true, emit the name
  · rename_i l
    have h1 : Runs (spec P) (.run (.posT l) ![false :: w, Nat.bits m, [], buf, []])
        (.run (.em (some l)) ![w, Nat.bits m, [], true :: buf, []]) 1 := by sm2
    have := h1.trans (em_runs P (some l) w [] (Nat.bits m) (true :: buf))
    exact ⟨1 + ((Nat.bits m).length + 1), by omega, by simpa [stepA, List.append_assoc] using this⟩
  -- posT, true
  · exact ⟨1, by omega, by sm2⟩

theorem end_runs (A : Ab) (m : ℕ) (buf : List Bool) :
    Runs (spec P) (.run (qOf A) ![[], Nat.bits m, [], buf, []])
      (.run .clr ![[], Nat.bits m, [], (finA P A).reverse ++ buf, []]) 1 := by
  cases A <;> sm2

theorem runA_m_le : ∀ (w : List Bool) (A : Ab) (m : ℕ), (runA P A m w).2 ≤ m + w.length
  | [], A, m => by simp [runA]
  | b :: w, A, m => by
    have h1 := stepA_m_le P A m b
    have h2 := runA_m_le w (stepA P A m b).1 (stepA P A m b).2.1
    simp only [runA, List.length_cons]
    omega

theorem runA_out_le : ∀ (w : List Bool) (A : Ab) (m : ℕ),
    (runA P A m w).1.length ≤ w.length * (P.flag.length + 2 * (m + w.length) + 2) + P.endm.length
  | [], A, m => by cases A <;> simp [runA, finA]
  | b :: w, A, m => by
    have h1 := stepA_m_le P A m b
    have h2 := runA_out_le w (stepA P A m b).1 (stepA P A m b).2.1
    have h3 := stepA_out_le P A m b
    have h4 : w.length * (P.flag.length + 2 * ((stepA P A m b).2.1 + w.length) + 2) ≤
        w.length * (P.flag.length + 2 * (m + 1 + w.length) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [runA, List.length_cons, List.length_append]
    nlinarith

theorem read_runs : ∀ (w : List Bool) (A : Ab) (m : ℕ) (buf : List Bool),
    ∃ t ≤ w.length * (2 * (m + w.length) + 3) + 1,
      Runs (spec P) (.run (qOf A) ![w, Nat.bits m, [], buf, []])
        (.run .clr ![[], Nat.bits (runA P A m w).2, [], (runA P A m w).1.reverse ++ buf, []]) t
  | [], A, m, buf => ⟨1, by simp, by simpa [runA] using end_runs P A m buf⟩
  | b :: w, A, m, buf => by
    obtain ⟨t₁, ht₁, h1⟩ := step_runs P A m b w buf
    obtain ⟨t₂, ht₂, h2⟩ := read_runs w (stepA P A m b).1 (stepA P A m b).2.1
      ((stepA P A m b).2.2.reverse ++ buf)
    have hm := stepA_m_le P A m b
    have h4 : w.length * (2 * ((stepA P A m b).2.1 + w.length) + 3) ≤
        w.length * (2 * (m + 1 + w.length) + 3) := Nat.mul_le_mul_left _ (by omega)
    refine ⟨t₁ + t₂, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    · have := h1.trans h2
      simpa [runA, List.reverse_append, List.append_assoc] using this

/-! ### The machine computes `fn P` in polynomial time -/

/-- **`fn P` is a polynomial-time TM2 computation** (one machine for each output code). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (fn P) :=
  StackMachine.computable (spec P) .skipV 0 4 (fn P)
    (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C (P.flag.length + 6) * Polynomial.X +
      Polynomial.C (P.endm.length + 3)) fun w => by
    obtain ⟨t, ht, h1⟩ := read_runs P w .skipV 0 []
    simp only [List.append_nil] at h1
    have h2 := clr_runs P (Nat.bits (runA P .skipV 0 w).2) (runA P .skipV 0 w).1.reverse
    have h3 := fl_runs P (runA P .skipV 0 w).1.reverse []
    have hmf := runA_m_le P w .skipV 0
    have hbf := bits_length_le (runA P .skipV 0 w).2
    have hout := runA_out_le P w .skipV 0
    refine ⟨t + ((Nat.bits (runA P .skipV 0 w).2).length + 1) +
      ((runA P .skipV 0 w).1.reverse.length + 1), ?_, ?_⟩
    · simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Nat.zero_add] at ht hout ⊢
      push_cast
      nlinarith
    · rw [upd5, upd5']
      have := (h1.trans h2).trans h3
      simp only [List.append_nil, List.reverse_reverse, Nat.zero_bits, qOf] at this
      simpa only [fn] using this

/-! ## `fn P` on unary formula codes -/

/-- OpenAI's unary word `1^n 0` (`encodeWord`). -/
def uw (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Output prefix. -/
def pre (o : List Bool) (r : List Bool × ℕ) : List Bool × ℕ := (o ++ r.1, r.2)

theorem pre_pre (o o' : List Bool) (r : List Bool × ℕ) : pre o (pre o' r) = pre (o ++ o') r := by
  simp [pre, List.append_assoc]

theorem pre_nil (r : List Bool × ℕ) : pre [] r = r := by simp [pre]

theorem runA_cons (A : Ab) (m : ℕ) (b : Bool) (w : List Bool) :
    runA P A m (b :: w) = pre (stepA P A m b).2.2 (runA P (stepA P A m b).1 (stepA P A m b).2.1 w) := rfl

theorem ticks_skipV (m n : ℕ) (w : List Bool) :
    runA P .skipV m (List.replicate n true ++ w) = runA P .skipV m w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, runA_cons]; simpa [stepA, pre_nil] using ih

theorem ticks_skipC (m n : ℕ) (w : List Bool) :
    runA P .skipC m (List.replicate n true ++ w) = runA P .skipC m w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, runA_cons]; simpa [stepA, pre_nil] using ih

theorem ticks_posT (l : Fin 3) (m n : ℕ) (w : List Bool) :
    runA P (.posT l) m (List.replicate n true ++ w) = runA P (.posT l) m w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, runA_cons]; simpa [stepA, pre_nil] using ih

theorem ticks_cnt (m n : ℕ) (w : List Bool) :
    runA P .cnt m (List.replicate n true ++ w) = runA P .cnt (m + n) w := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, runA_cons]
    simp only [stepA, pre_nil]
    rw [ih]; congr 1; omega

theorem ticks_idx (l : Fin 3) (m n : ℕ) (w : List Bool) :
    runA P (.idx l) m (List.replicate n true ++ w) = runA P (.idx l) (m + n) w := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, runA_cons]
    simp only [stepA, pre_nil]
    rw [ih]; congr 1; omega

theorem word_skipV (m a : ℕ) (w : List Bool) :
    runA P .skipV m (uw a ++ w) = runA P (if P.cnt then .cnt else .skipC) m w := by
  rw [uw, List.append_assoc, ticks_skipV, List.singleton_append, runA_cons]
  simp [stepA, pre_nil]

theorem word_skipC (m a : ℕ) (w : List Bool) : runA P .skipC m (uw a ++ w) = runA P .cstart m w := by
  rw [uw, List.append_assoc, ticks_skipC, List.singleton_append, runA_cons]
  simp [stepA, pre_nil]

theorem word_cnt (m a : ℕ) (w : List Bool) :
    runA P .cnt m (uw a ++ w) = pre (frameL (Nat.bits (m + a))) (runA P .cstart 0 w) := by
  rw [uw, List.append_assoc, ticks_cnt, List.singleton_append, runA_cons]
  simp [stepA]

theorem word_idx (l : Fin 3) (m i : ℕ) (w : List Bool) :
    runA P (.idx l) m (uw i ++ w) = runA P (.pos l) (m + i) w := by
  rw [uw, List.append_assoc, ticks_idx, List.singleton_append, runA_cons]
  simp [stepA, pre_nil]

theorem word_pos (l : Fin 3) (m p : ℕ) (w : List Bool) :
    runA P (.pos l) m (uw p ++ w) =
      pre (decide (p ≠ 0) :: frameL (Nat.bits m)) (runA P (nxt l) 0 w) := by
  cases p with
  | zero => simp [uw, runA_cons, stepA]
  | succ p =>
    simp only [uw, List.replicate_succ, List.cons_append, List.append_assoc, List.singleton_append]
    rw [runA_cons]; simp only [stepA, pre_nil]
    rw [ticks_posT, runA_cons]; simp [stepA]

theorem word_cstart (i : ℕ) (w : List Bool) :
    runA P .cstart 0 (uw i ++ w) = pre P.flag (runA P (.pos 0) i w) := by
  cases i with
  | zero => simp [uw, runA_cons, stepA]
  | succ i =>
    simp only [uw, List.replicate_succ, List.cons_append, List.append_assoc, List.singleton_append]
    rw [runA_cons]; simp only [stepA]
    rw [ticks_idx, runA_cons]
    simp only [stepA, pre_nil]
    congr 2; omega

/-- A literal (index, sign) in OpenAI's unary code: two words, the sign as 0 or 1. -/
def litU (x : ℕ × Bool) : List Bool := uw x.1 ++ uw (if x.2 then 1 else 0)

/-- A literal in framed binary: the sign, then the framed binary name. -/
def litB (x : ℕ × Bool) : List Bool := x.2 :: frameL (Nat.bits x.1)

/-- A clause in the unary code. -/
def clU (c : Fin 3 → ℕ × Bool) : List Bool := litU (c 0) ++ litU (c 1) ++ litU (c 2)

/-- A clause in the output code. -/
def clB (c : Fin 3 → ℕ × Bool) : List Bool := P.flag ++ litB (c 0) ++ litB (c 1) ++ litB (c 2)

theorem decide_sign (b : Bool) : decide ((if b then 1 else 0 : ℕ) ≠ 0) = b := by cases b <;> rfl

theorem clause_run (c : Fin 3 → ℕ × Bool) (w : List Bool) :
    runA P .cstart 0 (clU c ++ w) = pre (clB P c) (runA P .cstart 0 w) := by
  simp only [clU, litU, List.append_assoc]
  rw [word_cstart, word_pos]
  have e0 : nxt 0 = .idx 1 := rfl
  have e1 : nxt 1 = .idx 2 := rfl
  have e2 : nxt 2 = .cstart := rfl
  rw [e0, word_idx, word_pos, e1, word_idx, word_pos, e2]
  simp only [pre_pre, Nat.zero_add, decide_sign, clB, litB, List.append_assoc, List.cons_append,
    List.nil_append]

theorem clauses_run (cs : List (Fin 3 → ℕ × Bool)) :
    runA P .cstart 0 (cs.flatMap clU) = (cs.flatMap (clB P) ++ P.endm, 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, clause_run, ih]
    simp [pre, List.append_assoc]

/-- **`fn P` on every unary formula code**: `variables`, the clause count, the clauses. -/
theorem fn_formula (V : ℕ) (cs : List (Fin 3 → ℕ × Bool)) :
    fn P (uw V ++ uw cs.length ++ cs.flatMap clU) =
      (if P.cnt then frameL (Nat.bits cs.length) else []) ++ cs.flatMap (clB P) ++ P.endm := by
  unfold fn
  rw [List.append_assoc, word_skipV]
  cases h : P.cnt
  · simp only [Bool.false_eq_true, ite_false]
    rw [word_skipC, clauses_run]; simp
  · simp only [ite_true]
    rw [word_cnt, clauses_run]; simp [pre, List.append_assoc]

end UnaryClauses

#print axioms UnaryClauses.computable
#print axioms UnaryClauses.fn_formula
