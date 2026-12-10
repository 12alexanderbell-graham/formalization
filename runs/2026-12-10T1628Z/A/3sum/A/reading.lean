import Mathlib

/-!
# Blind reading A: Alman and Vassilevska Williams, arXiv:2610.06783v1

Theorems 19 and 22 and the Zero-Weight case of Corollary 39, stated on an explicitly defined
word RAM.  Exponents are written as exact rationals: `epsT = 17 / 10000`,
3SUM exponent `19992 / 10000`, (min,+)/APSP exponent `299942 / 100000`.

Machine model (section `Machine`): a word RAM with a finite program of instructions on
memory cells indexed by `ℕ`.  The word size is `w = c * Nat.clog 2 (n + 2)` for a constant
`c : ℕ` chosen by the algorithm (after `ν`, and after `k` in Corollary 39).  Every
arithmetic result is reduced modulo `2 ^ w`, so every cell holds a `w`-bit word at all times;
indirect addresses are words, so at most `2 ^ w` cells are reachable indirectly (plus the
finitely many direct addresses written in the program).  One instruction is one step.
-/

namespace Reader3SA

open scoped BigOperators

/-! ## Machine -/

/-- Instructions.  `d a b s` are direct addresses (constants of the program); `t` is a program
line.  `load d a` is `M[d] := M[M[a]]`, `store a s` is `M[M[a]] := M[s]`. -/
inductive Instr where
  | const (d c : ℕ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | band (d a b : ℕ)
  | bor (d a b : ℕ)
  | bxor (d a b : ℕ)
  | shl (d a b : ℕ)
  | shr (d a b : ℕ)
  | load (d a : ℕ)
  | store (a s : ℕ)
  | jlt (a b t : ℕ)
  | jmp (t : ℕ)
  | halt

/-- A deterministic algorithm: one finite program, the same for every input size `n`. -/
abbrev Program := List Instr

structure State where
  pc : ℕ
  mem : ℕ → ℕ

/-- Reduction of a natural number to a `w`-bit word. -/
def wrap (w x : ℕ) : ℕ := x % 2 ^ w

/-- Write the word `wrap w x` into cell `d` and go to the next line. -/
def State.put (s : State) (w d x : ℕ) : State :=
  ⟨s.pc + 1, Function.update s.mem d (wrap w x)⟩

/-- One instruction; `none` means the machine has halted. -/
def exec (w : ℕ) (s : State) : Instr → Option State
  | .const d c => some (s.put w d c)
  | .add d a b => some (s.put w d (s.mem a + s.mem b))
  | .sub d a b => some (s.put w d (s.mem a + 2 ^ w - s.mem b))
  | .mul d a b => some (s.put w d (s.mem a * s.mem b))
  | .div d a b => some (s.put w d (s.mem a / s.mem b))
  | .band d a b => some (s.put w d (s.mem a &&& s.mem b))
  | .bor d a b => some (s.put w d (s.mem a ||| s.mem b))
  | .bxor d a b => some (s.put w d (s.mem a ^^^ s.mem b))
  | .shl d a b => some (s.put w d (s.mem a * 2 ^ s.mem b))
  | .shr d a b => some (s.put w d (s.mem a / 2 ^ s.mem b))
  | .load d a => some (s.put w d (s.mem (s.mem a)))
  | .store a v => some ⟨s.pc + 1, Function.update s.mem (s.mem a) (wrap w (s.mem v))⟩
  | .jlt a b t => some ⟨if s.mem a < s.mem b then t else s.pc + 1, s.mem⟩
  | .jmp t => some ⟨t, s.mem⟩
  | .halt => none

/-- One step: execute the instruction at `pc`; a `pc` outside the program also halts. -/
def step (w : ℕ) (P : Program) (s : State) : Option State :=
  match P[s.pc]? with
  | none => none
  | some i => exec w s i

/-- Run for at most `t` steps (a halted machine stays where it is). -/
def run (w : ℕ) (P : Program) : ℕ → State → State
  | 0, s => s
  | t + 1, s =>
    match step w P s with
    | none => s
    | some s' => run w P t s'

def Halted (w : ℕ) (P : Program) (s : State) : Prop := step w P s = none

/-- The word size: `c` times `⌈log₂ (n + 2)⌉`, `c` a constant chosen by the algorithm. -/
def wordSize (c n : ℕ) : ℕ := c * Nat.clog 2 (n + 2)

/-- Two's-complement encoding of an integer in a `w`-bit word. -/
def enc (w : ℕ) (x : ℤ) : ℕ := (x % (2 ^ w : ℤ)).toNat

/-- Two's-complement decoding of a `w`-bit word. -/
def dec (w : ℕ) (m : ℕ) : ℤ := if m < 2 ^ (w - 1) then (m : ℤ) else (m : ℤ) - 2 ^ w

/-- Initial memory: cell `0` holds `n`, cells `1, …, L` hold the input integers, every other
cell holds `0`. -/
def initMem (w n L : ℕ) (f : Fin L → ℤ) : ℕ → ℕ := fun a =>
  if a = 0 then wrap w n else if h : a - 1 < L then enc w (f ⟨a - 1, h⟩) else 0

/-- Row-major flattening of `m` blocks of `n × n` integers: entry `(b, i, j)` goes to
position `(b * n + i) * n + j`, hence to cell `1 + (b * n + i) * n + j`. -/
def flat {m n : ℕ} (F : Fin m → Fin n → Fin n → ℤ) : Fin (m * n * n) → ℤ := fun q =>
  F (finProdFinEquiv.symm (finProdFinEquiv.symm q).1).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm q).1).2 (finProdFinEquiv.symm q).2

/-- A computational problem: instances of size `n`, the admissible ones, their input layout
as a list of integers, and what the final memory must satisfy. -/
structure Problem where
  Inst : ℕ → Type
  valid : (n : ℕ) → Inst n → Prop
  len : ℕ → ℕ
  cells : (n : ℕ) → Inst n → Fin (len n) → ℤ
  correct : (w n : ℕ) → Inst n → (ℕ → ℕ) → Prop

/-- "A deterministic algorithm solves `Q` in `O(n ^ r)` time on a word RAM with `O(log n)`-bit
words": one constant `c` and one program `P`, which halts with a correct final memory on
every admissible instance of every size, after at most `C * n ^ r` steps once `n ≥ N`. -/
def SolvesInTime (Q : Problem) (r : ℝ) : Prop :=
  ∃ c : ℕ, ∃ P : Program, ∃ C : ℝ, ∃ N : ℕ,
    ∀ n : ℕ, ∀ x : Q.Inst n, Q.valid n x →
      ∃ t : ℕ,
        Halted (wordSize c n) P
            (run (wordSize c n) P t ⟨0, initMem (wordSize c n) n (Q.len n) (Q.cells n x)⟩) ∧
          Q.correct (wordSize c n) n x
            (run (wordSize c n) P t ⟨0, initMem (wordSize c n) n (Q.len n) (Q.cells n x)⟩).mem ∧
          (N ≤ n → (t : ℝ) ≤ C * (n : ℝ) ^ r)

/-- Output convention for decision problems: cell `0` holds `1` for yes and `0` for no. -/
def DecisionOut (yes : Prop) (m : ℕ → ℕ) : Prop := (yes → m 0 = 1) ∧ (¬ yes → m 0 = 0)

/-- `|x| ≤ n ^ ν` (real power, `ν : ℝ`). -/
def Bounded (ν : ℝ) (n : ℕ) (x : ℤ) : Prop := |(x : ℝ)| ≤ (n : ℝ) ^ ν

/-! ## Problems -/

/-- 3SUM: `n` integers; yes iff three of them at pairwise distinct positions sum to `0`. -/
def threeSum (ν : ℝ) : Problem where
  Inst n := Fin n → ℤ
  valid n a := ∀ i, Bounded ν n (a i)
  len n := n
  cells _ a := a
  correct _ _ a m :=
    DecisionOut (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ a i + a j + a k = 0) m

/-- Exact Triangle: complete tripartite graph on parts `A, B, C` of `n` vertices each;
block `0` is `w(a,b)`, block `1` is `w(b,c)`, block `2` is `w(a,c)`. -/
def exactTriangle (ν : ℝ) : Problem where
  Inst n := Fin 3 → Fin n → Fin n → ℤ
  valid n W := ∀ e i j, Bounded ν n (W e i j)
  len n := 3 * n * n
  cells _ W := flat W
  correct _ _ W m := DecisionOut (∃ a b c, W 0 a b + W 1 b c + W 2 a c = 0) m

/-- `v` is the `(i, j)` entry of the (min,+)-product: `min_k (A i k + B k j)`. -/
def IsMinPlus {n : ℕ} (A B : Fin n → Fin n → ℤ) (i j : Fin n) (v : ℤ) : Prop :=
  (∃ k, v = A i k + B k j) ∧ ∀ k, v ≤ A i k + B k j

/-- (min,+)-product of two `n × n` integer matrices (block `0` is `A`, block `1` is `B`);
output: entry `(i, j)` in two's complement in cell `1 + i * n + j`. -/
def minPlus (ν : ℝ) : Problem where
  Inst n := Fin 2 → Fin n → Fin n → ℤ
  valid n M := ∀ e i j, Bounded ν n (M e i j)
  len n := 2 * n * n
  cells _ M := flat M
  correct w n M m := ∀ i j : Fin n, IsMinPlus (M 0) (M 1) i j (dec w (m (1 + (i * n + j))))

/-- A walk in a directed graph on `Fin n`: vertices `v 0, …, v len`. -/
structure Walk (n : ℕ) where
  len : ℕ
  v : Fin (len + 1) → Fin n

/-- Directed graph with integer weights; `none` is an absent edge. -/
abbrev Digraph (n : ℕ) := Fin n → Fin n → Option ℤ

def Walk.Ok {n : ℕ} (G : Digraph n) (p : Walk n) : Prop :=
  ∀ k : Fin p.len, (G (p.v k.castSucc) (p.v k.succ)).isSome

def Walk.weight {n : ℕ} (G : Digraph n) (p : Walk n) : ℤ :=
  ∑ k : Fin p.len, (G (p.v k.castSucc) (p.v k.succ)).getD 0

def Walk.From {n : ℕ} (p : Walk n) (i j : Fin n) : Prop := p.v 0 = i ∧ p.v (Fin.last _) = j

/-- No negative cycles: every closed walk has weight `≥ 0`. -/
def NoNegCycle {n : ℕ} (G : Digraph n) : Prop :=
  ∀ p : Walk n, p.Ok G → p.v 0 = p.v (Fin.last _) → 0 ≤ p.weight G

/-- APSP on a directed graph.  Input: block `0` = presence flags (`1`/`0`), block `1` =
weights (`0` where absent).  Output: cell `1 + i * n + j` is `1` iff `j` is reachable from
`i` (and `0` otherwise), and then cell `1 + n * n + i * n + j` holds the shortest-path
distance (minimum weight of a walk from `i` to `j`) in two's complement. -/
def apsp (ν : ℝ) : Problem where
  Inst n := Digraph n
  valid n G := (∀ i j x, G i j = some x → Bounded ν n x) ∧ NoNegCycle G
  len n := 2 * n * n
  cells _ G := flat ![fun i j => if (G i j).isSome then 1 else 0, fun i j => (G i j).getD 0]
  correct w n G m := ∀ i j : Fin n,
    ((∃ p : Walk n, p.Ok G ∧ p.From i j) →
        m (1 + (i * n + j)) = 1 ∧
        (∃ p : Walk n, p.Ok G ∧ p.From i j ∧ dec w (m (1 + n * n + (i * n + j))) = p.weight G) ∧
        ∀ p : Walk n, p.Ok G → p.From i j → dec w (m (1 + n * n + (i * n + j))) ≤ p.weight G) ∧
    ((¬ ∃ p : Walk n, p.Ok G ∧ p.From i j) → m (1 + (i * n + j)) = 0)

/-- Total edge weight of the `k`-clique `v` (one vertex per part) in the complete
`k`-partite graph with weights `W p q x y` on edges between parts `p < q`. -/
def cliqueWeight {k n : ℕ} (W : Fin k → Fin k → Fin n → Fin n → ℤ) (v : Fin k → Fin n) : ℤ :=
  ∑ p : Fin k, ∑ q : Fin k, if p < q then W p q (v p) (v q) else 0

/-- Zero-Weight `k`-Clique.  Input: block `p * k + q` holds `W p q` for `p < q` and zeros
otherwise (so the cell of `(p, q, x, y)` is `1 + ((p * k + q) * n + x) * n + y`). -/
def zeroClique (k : ℕ) (ν : ℝ) : Problem where
  Inst n := Fin k → Fin k → Fin n → Fin n → ℤ
  valid n W := ∀ p q, p < q → ∀ x y, Bounded ν n (W p q x y)
  len n := k * k * n * n
  cells _ W := flat fun b x y =>
    if (finProdFinEquiv.symm b).1 < (finProdFinEquiv.symm b).2 then
      W (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 x y else 0
  correct _ n W m := DecisionOut (∃ v : Fin k → Fin n, cliqueWeight W v = 0) m

/-- `ε_T` of Theorem 19. -/
noncomputable def epsT : ℝ := 17 / 10000

/-! ## Claims -/

/-- Theorem 19 (bound `O(n ^ (3 - ε_T))`). -/
theorem reading_thm19 :
    ∀ ν : ℝ, 1 ≤ ν → SolvesInTime (exactTriangle ν) (3 - epsT) := sorry

/-- Theorem 22, 3SUM in `O(n ^ (19992 / 10000))`. -/
theorem reading_thm22_3sum :
    ∀ ν : ℝ, SolvesInTime (threeSum ν) ((19992 : ℝ) / 10000) := sorry

/-- Theorem 22, (min,+)-product in `O(n ^ (299942 / 100000))`. -/
theorem reading_thm22_minplus :
    ∀ ν : ℝ, SolvesInTime (minPlus ν) ((299942 : ℝ) / 100000) := sorry

/-- Theorem 22, APSP in `O(n ^ (299942 / 100000))`. -/
theorem reading_thm22_apsp :
    ∀ ν : ℝ, SolvesInTime (apsp ν) ((299942 : ℝ) / 100000) := sorry

/-- Corollary 39, Zero-Weight `k`-Clique in `O(n ^ (k - ε_T ⌊k/3⌋))`. -/
theorem reading_cor39_zero :
    ∀ k : ℕ, 3 ≤ k → ∀ ν : ℝ, 1 ≤ ν →
      SolvesInTime (zeroClique k ν) ((k : ℝ) - epsT * ((k / 3 : ℕ) : ℝ)) := sorry

end Reader3SA

/-
## Ambiguities and choices

1. Machine model.  Memory `ℕ → ℕ`, program counter, a finite `List Instr`.  Instructions:
   constant load, add, sub, mul, div, and, or, xor, shift left/right, indirect load/store,
   jump-if-less, jump, halt.  Every result is reduced mod `2 ^ w` (`wrap`), and initial cells
   are `< 2 ^ w`, so every cell is a `w`-bit word throughout (`store` also wraps, which is a
   no-op under that invariant).  One instruction = one step.  Not too strong: no instruction
   loops, no unbounded words (every operand is a word, every result is reduced to a word),
   indirect addressing only through words (≤ `2 ^ w` cells reachable indirectly, plus the
   finitely many direct addresses fixed in the program, independent of `n`), program
   constants are fixed independently of `n` and are also reduced to words.  `mul`, `div`,
   shifts and bitwise operations on single words are the standard word-RAM unit-cost
   operations.  Not too weak: the program can read every input cell (choose `c` with
   `2 ^ w > 3 * n * n + 1`, etc.), compare (`jlt`), branch, do arithmetic, and the input
   numbers fit in one word each once `c` is large compared with `ν`.
   Junk: `div` by `0` gives `0` (Lean's `Nat` division); a real machine would trap; the
   program can test the divisor first, so this adds nothing.  `sub` is computed as
   `M[a] + 2^w - M[b]` before wrapping, which never truncates in `ℕ` because `M[b] < 2^w`.
   Shift amounts may be as large as `2 ^ w - 1`; the result is still wrapped to one word.
   Memory outside the input is initialised to `0` (standard; the running times here are at
   least input size, so this does not matter).  A `pc` outside the program halts.

2. Word size.  `w = c * Nat.clog 2 (n + 2)`, with `c : ℕ` chosen existentially together with
   the program, after `ν` (and after `k`).  This is "`O(log n)`-bit words" with the constant
   fixed by the algorithm, as is standard; `c` must depend on `ν` because one word has to hold
   numbers of size `n ^ ν`.  `n + 2` avoids `clog` of `0` and `1` (so `w ≥ c` for every `n`).
   Alternative (stronger) readings: one `c` for all `ν`, or correctness for every word size
   in a range `[log n, c log n]`; not taken, since the paper fixes `ν` first.

3. Input layout.  Cell `0` holds `n` (mod `2^w`), cells `1 … L` hold the input integers in
   two's complement (`enc`, i.e. `x mod 2^w`), everything else is `0`.  If `c` is too small
   the encoding loses information; that only makes the task harder, so it cannot make a claim
   easier.  Matrices / blocks are row-major (`flat` via `finProdFinEquiv`, whose value is
   `x.2 + n * x.1`).  `k` (Corollary 39) and `ν` are constants of the program, not input.

4. Output.  Decision problems: cell `0` is `1` for yes, `0` for no (`DecisionOut`).
   (min,+)-product: cell `1 + i*n + j` holds entry `(i,j)` in two's complement, and the
   *decoded* value (`dec`) must equal the true minimum, so a too-small word cannot satisfy the
   specification by giving the answer only mod `2^w`.  APSP: flag in cell `1 + i*n + j`
   (1 = reachable, 0 = not), distance in cell `1 + n*n + i*n + j`.  Distances are minimum
   weights over all walks (characterised as "attained and a lower bound", which exists by
   the no-negative-cycle hypothesis; `d(i,i) = 0` via the empty walk).  Output cells may
   overwrite the input.  `dec` uses `w - 1` (ℕ subtraction): for `w = 0` it can only decode
   `0`, which makes the task harder, not easier.

5. Problems.  3SUM: "three of them" read as three pairwise distinct positions (repeated values
   at different positions are allowed); the variants (with repetition, three lists) are
   inter-reducible in linear time, so the exponent is unaffected.  Exact Triangle: three
   weight matrices on `A×B`, `B×C`, `A×C`, as in the definition in Section 3.  APSP: directed,
   absent edge = `none` (flag `0`), self-loops allowed, "no negative cycles" = every closed
   walk has weight `≥ 0`; the weight bound applies to present edges only.  Zero-Weight
   k-Clique: weights only on edges between distinct parts (`p < q`), each edge counted once;
   the bound applies to those; "zero" means total weight exactly `0`.

6. Bounds `|x| ≤ n ^ ν`.  Real power `(n : ℝ) ^ ν` with `ν : ℝ`.  Theorem 19 and Corollary 39
   take `ν ≥ 1` as printed; Theorem 22 says only "Let ν be a constant", so all real `ν` are
   taken (for `n ≥ 1` a smaller `ν` only restricts the inputs further, so this is not
   stronger in substance).  Junk: `0 ^ ν` is `0` for `ν ≠ 0` (`1` for `ν = 0`), but at
   `n = 0` there are no numbers in any instance, so nothing depends on it.

7. Time and `O(n ^ r)`.  `t` = number of executed instructions until halting, counted from the
   initial state (the input is already in memory; reading it costs steps).  `O(n ^ r)` means
   `∃ C N, ∀ n ≥ N, t ≤ C * n ^ r` (real power); halting and correctness are required for
   every `n`, the bound only for `n ≥ N` (so `0 ^ r = 0` at `n = 0` cannot force a
   zero-step program, and it cannot help either).  `C` and `N` may depend on `ν` and `k`.
   Since `run` stays put after halting, "halted after `t` steps" with `t ≤ bound` means the
   halting time is `≤ bound`.

8. Exponents.  `ε_T = 17/10000`; Theorem 19: `3 - ε_T`; 3SUM: `19992/10000`;
   (min,+) and APSP: `299942/100000` (the "Using Corollary [cor:zt] instead" bounds of
   Theorem 22, as the brief asks; Theorem 2 rounds these to `29995/10000`).
   Corollary 39: `k - ε_T * ⌊k/3⌋` with `⌊k/3⌋` the `ℕ` division `k / 3`, which is the floor.
   No ℕ subtraction occurs in the exponents (they are real).

9. Order of quantifiers.  `∀ ν, ∃ c P C N, ∀ n x` (and `∀ k ≥ 3, ∀ ν ≥ 1` first in Corollary 39):
   one algorithm per constant `ν` (and `k`), as "For every constant ν ≥ 1, … can be solved by
   a deterministic algorithm".  "Deterministic": `step` is a function, so every program is
   deterministic; no randomness is available.

10. Not formalised: the `log n` factors and intermediate bounds of Theorems 19 and 22
   (e.g. `n^{3-1/648} log^2 n`, `n^{2-1/1296+o(1)}`), Theorem 21 (reductions), the
   min/max-weight parts of Corollary 39, the real-RAM part of Theorem 2.
-/
